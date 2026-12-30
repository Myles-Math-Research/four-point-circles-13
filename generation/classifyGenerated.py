# SPDX-License-Identifier: MIT
"""Write a generated Lean source, or compare its text without modifying any file."""
from pathlib import Path
import sys

def emit_lean(path: Path, source: str) -> None:
    if path.parent != Path(__file__).resolve().parent or not path.name.startswith('classify') or path.suffix != '.lean':
        raise ValueError(f"unexpected target {path}")
    if '--check' in sys.argv[1:]:
        if path.read_text(encoding='utf-8-sig') != source:
            raise ValueError(f"regenerated text differs from {path.name}")
    else:
        path.write_text(source, encoding='utf-8', newline='\n')
