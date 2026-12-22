#!/usr/bin/env python3
"""Check the Lean transcription of Tamarin's cached Diffie-Hellman intruder rules.

    python3 scripts/dh_table.py --check     # compare, exit 1 on a difference
    python3 scripts/dh_table.py --write     # rewrite the generated block

Both Tamarin provers use the 51 rules in `data/intruder_variants_dh.spthy`.
See `docs/methods.md` for the origin of the generated rules and the pinned upstream file.

The generated block in `tamarin/TamarinCertCore/DH/Table.lean` lies between
`-- BEGIN dh_table.py` and `-- END dh_table.py`.

The script parses every rule of the source and prints it as one Lean line, in the order of the
file, with the notation of `Table.lean`:

    v n          the message variable `x.n` (`x` for n = 0)
    ex a b       `a^b`  (`exp`)
    iv a         `inv(a)`
    ml [a, …]    the product `a*…` of two or more factors, as Tamarin prints the flattened
                 AC term (`Table.lean` nests it to the right)
    k "f" []     the constant `f` (`one`, `DH_neutral`)
    ku t, kd t   the facts `!KU(t)`, `!KD(t)` (as an action, `!KU(t)` is `KU(t)`)
    row ref "name" [premises] [actions] [conclusions]
                 with `ref` the reference `.constr "f"` of a rule `c_f` and `.destr "_f"`
                 of a rule `d_f` (Tamarin's `DestrRule "_f"`)

`--check` compares that text with the block of `Table.lean`, line by line, so the Lean constant
is the file's rules and nothing else. A reviewer re-runs it after any change of either file.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "data" / "intruder_variants_dh.spthy"
DST = ROOT / "tamarin" / "TamarinCertCore" / "DH" / "Table.lean"
BEGIN, END = "-- BEGIN dh_table.py", "-- END dh_table.py"

TOKEN = re.compile(r"\s*(x(?:\.\d+)?|[A-Za-z_][A-Za-z_0-9]*|\(|\)|\^|\*|,)")


def tokens(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            raise SystemExit(f"cannot read term at {s[i:]!r}")
        out.append(m.group(1))
        i = m.end()
    return out


class Parser:
    """Terms: prod := pow ('*' pow)*; pow := atom ('^' atom)?; atom := '(' prod ')' |
    f '(' prod (',' prod)* ')' | constant | variable."""

    def __init__(self, s):
        self.t, self.i = tokens(s), 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, tok=None):
        x = self.peek()
        if x is None or (tok is not None and x != tok):
            raise SystemExit(f"expected {tok!r}, got {x!r} in {' '.join(self.t)}")
        self.i += 1
        return x

    def done(self):
        if self.peek() is not None:
            raise SystemExit(f"trailing {self.t[self.i:]} in {' '.join(self.t)}")

    def prod(self):
        fs = [self.pow()]
        while self.peek() == "*":
            self.eat("*")
            fs.append(self.pow())
        return fs[0] if len(fs) == 1 else ("mult", fs)

    def pow(self):
        a = self.atom()
        if self.peek() == "^":
            self.eat("^")
            return ("exp", [a, self.atom()])
        return a

    def atom(self):
        x = self.eat()
        if x == "(":
            a = self.prod()
            self.eat(")")
            return a
        if re.fullmatch(r"x(\.\d+)?", x):
            return ("var", int(x[2:]) if "." in x else 0)
        if self.peek() == "(":
            self.eat("(")
            args = [self.prod()]
            while self.peek() == ",":
                self.eat(",")
                args.append(self.prod())
            self.eat(")")
            return (x, args)
        return (x, [])


def lean_term(t):
    f, a = t
    if f == "var":
        return f"(v {a})"
    if f == "exp":
        return f"(ex {lean_term(a[0])} {lean_term(a[1])})"
    if f == "inv":
        return f"(iv {lean_term(a[0])})"
    if f == "mult":
        return "(ml [" + ", ".join(lean_term(x) for x in a) + "])"
    if not a:
        return f'(k "{f}" [])'
    raise SystemExit(f"unexpected symbol {f}")


FACT = re.compile(r"!(KU|KD)\(\s*(.*?)\s*\)\s*$")


def facts(s):
    s = s.strip()
    if not s:
        return []
    # split at top-level commas
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        depth += ch == "("
        depth -= ch == ")"
        cur += ch
    out.append(cur)
    res = []
    for fa in out:
        m = FACT.match(fa.strip())
        if not m:
            raise SystemExit(f"cannot read fact {fa!r}")
        p = Parser(m.group(2))
        t = p.prod()
        p.done()
        res.append(f"{m.group(1).lower()} {lean_term(t)}")
    return "[" + ", ".join(res) + "]"


RULE = re.compile(
    r"rule \(modulo AC\) (\w+):\s*\[(.*?)\]\s*(?:--\[(.*?)\]->|-->)\s*\[(.*?)\]\s*(?=rule|\Z)", re.S)


def generate():
    text = SRC.read_text()
    rules = RULE.findall(text)
    if len(rules) != text.count("rule (modulo AC)"):
        raise SystemExit("not every rule of the source was read")
    lines = []
    for i, (name, prems, acts, concs) in enumerate(rules):
        sep = "," if i + 1 < len(rules) else ""
        kind, f = name.split("_", 1)
        ref = {"c": f'(.constr "{f}")', "d": f'(.destr "_{f}")'}[kind]
        lines.append(f'  row {ref} "{name}" {facts(prems)} {facts(acts)} {facts(concs)}{sep}')
    return lines


def block(text):
    ls = text.splitlines()
    b, e = ls.index(BEGIN), ls.index(END)
    return ls, b, e


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("--check", "--write"):
        raise SystemExit(__doc__)
    gen = generate()
    ls, b, e = block(DST.read_text())
    if sys.argv[1] == "--write":
        DST.write_text("\n".join(ls[: b + 1] + gen + ls[e:]) + "\n")
        print(f"wrote {len(gen)} rules")
        return
    cur = ls[b + 1 : e]
    if cur != gen:
        for i, (x, y) in enumerate(zip(cur, gen)):
            if x != y:
                print(f"row {i}: Table.lean has\n  {x}\nthe source gives\n  {y}")
                break
        else:
            print(f"Table.lean has {len(cur)} rows, the source {len(gen)}")
        sys.exit(1)
    print(f"ok: {len(gen)} rules of {SRC.name} match {DST.name}")


if __name__ == "__main__":
    main()
