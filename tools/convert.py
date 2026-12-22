"""Wrap a Tamarin .spthy file as a Lean theory. Lean handles parsing and preprocessing."""
from __future__ import annotations

import argparse
import os
import sys

SEMANTICS_IMPORT = "import Tamarin.DSL\n"
SEMANTICS_HEADER = SEMANTICS_IMPORT + "\nopen Tamarin.DSL"
DYLEAN_HEADER = "import TamarinDyLean.DyLean\n\nopen Tamarin.DSL"
END = "#end_spthy\n"


def lean_text(src: bytes, flags=(), include_dir: str | None = None, source_name: str = "",
              header: str = SEMANTICS_HEADER, namespace_suffix: str = "") -> str:
    """The Lean file for the spthy text `src`. `flags`: Tamarin's `-D`; `include_dir`: the directory
    against which `#include` paths are resolved, if it is not the Lean file's; `namespace_suffix`:
    appended to the theory's name for the namespace of its declarations."""
    origin = f" from `{source_name}`" if source_name else ""
    head = f"/- The spthy file{origin}, verbatim (spthy2lean). Regenerate instead of editing. -/\n" + header + "\n"
    if flags:
        head += f'set_option tamarin.flags {lean_string(",".join(flags))}\n'
    if namespace_suffix:
        head += f'set_option tamarin.namespaceSuffix {lean_string(namespace_suffix)}\n'
    if include_dir:
        head += f'set_option tamarin.includeDir {lean_string(include_dir)}\n'
    body = src.replace(b"\r\n", b"\n").decode("utf-8")
    if not body.endswith("\n"):
        body += "\n"
    return head + "\n" + body + END


def lean_string(s: str) -> str:
    """A Lean string literal for `s`, exact: `\\`, `"` and control characters other than the
    line feed and the tab escaped."""
    out = []
    for c in s:
        if c in '\\"':
            out.append("\\" + c)
        elif c in "\n\t":
            out.append(c)
        elif ord(c) < 0x20 or ord(c) == 0x7f:
            out.append(f"\\x{ord(c):02x}")
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def cmd_lean(a) -> int:
    """Emit a theory with the selected imports and optional model."""
    with open(a.file, "rb") as f:
        src = f.read()
    inc = os.path.dirname(os.path.abspath(a.file)) if b"#include" in src else None
    text = lean_text(src, a.define, inc, source_name=os.path.basename(a.file),
                     header=DYLEAN_HEADER if a.dylean else SEMANTICS_HEADER)
    if a.dylean:
        # The model of the file's theory `T`, as `T.DyLean` (`TamarinDyLean/DyLean.lean`).
        text += "\n#tamarin_dylean\n"
    if a.output:
        with open(a.output, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    return 0


def configure(c: argparse.ArgumentParser) -> None:
    c.add_argument("file")
    c.add_argument("-o", "--output", help="output .lean file (default: standard output)")
    c.add_argument("-D", "--define", action="append", default=[], help="#ifdef flag")
    mode = c.add_mutually_exclusive_group()
    mode.add_argument("--book", action="store_true", help=argparse.SUPPRESS)  # former spelling for the default
    mode.add_argument("--dylean", action="store_true", help="also derive a DyLean model from the semantics theory")
    c.set_defaults(fn=cmd_lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    configure(parser)
    sys.exit(cmd_lean(parser.parse_args()))
