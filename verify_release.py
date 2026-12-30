"""Check the bytes of every entry listed in SHA256SUMS using Python 3."""
from hashlib import sha256
from pathlib import Path
import re

def main():
    root = Path(__file__).resolve().parent
    seen = set()
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, sep, name = line.partition("  ")
        p = root / name
        if (not sep or not re.fullmatch("[a-f0-9]{64}", digest) or name in seen
                or "\\" in name or not name or name.startswith("/")
                or any(x in ("", ".", "..", ".git") for x in name.split("/"))
                or root not in p.resolve().parents or p.is_symlink()):
            raise SystemExit(f"Invalid checksum entry {line!r}")
        if not p.is_file() or sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or changed file {name}")
        seen.add(name)
    if not {"README.md", "FILES.json", "real/CirclesRealProof.lean"} <= seen:
        raise SystemExit("Incomplete checksum list")
    print(f"SHA-256 verified for {len(seen)} listed files.")

if __name__ == "__main__":
    main()
