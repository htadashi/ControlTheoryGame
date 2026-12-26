#!/usr/bin/env python3
"""Prints the Mathlib files that the game needs, for `lake exe cache get`.

With this version of Mathlib, `lake exe cache get Game` neither follows the imports of the game's own
files, nor those of ControlLib. This script does. Run it from the root of the repository, after Lake
has downloaded the dependencies.
"""

import re
import sys
from pathlib import Path

ROOTS = [Path("."), Path(".lake/packages/ControlLib")]
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.MULTILINE)


def source(module: str) -> "Path | None":
    for root in ROOTS:
        path = root / (module.replace(".", "/") + ".lean")
        if path.is_file():
            return path
    return None


if not ROOTS[1].is_dir():
    sys.exit("ControlLib is missing. Run `lake env true` first, which downloads the dependencies.")

mathlib, seen, todo = set(), set(), ["Game"]
while todo:
    module = todo.pop()
    if module in seen:
        continue
    seen.add(module)
    if module.split(".")[0] == "Mathlib":
        mathlib.add(module)
    elif (path := source(module)) is not None:
        todo += IMPORT.findall(path.read_text(encoding="utf-8"))

print("\n".join(sorted(mathlib)))
