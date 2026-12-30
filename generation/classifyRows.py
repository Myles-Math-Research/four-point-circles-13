# SPDX-License-Identifier: MIT
"""Pack the representative keys in the same order as the text files."""
from classifyGenerated import emit_lean
from pathlib import Path
HERE = Path(__file__).resolve().parent

def generate():
    lines = ["-- SPDX-License-Identifier: MIT", "-- Generated from classify18.txt and classify19.txt.",
             "import classifyKeys", "namespace Classify.Keys", "set_option maxRecDepth 5000"]
    for level in (18,19):
        keys = []
        for line in (HERE/f"classify{level}.txt").read_text().splitlines():
            triples = line.split()
            assert len(triples)==level
            keys.append("0x"+''.join(reversed(triples)))
        groups = []
        for i in range(0,len(keys),128):
            groups.append(f"r{level}_{i}")
            lines.append(f"def {groups[-1]} : List Nat := [\n  "+",\n  ".join(keys[i:i+128])+"]")
        lines.append(f"def keys{level} : List Nat := [{','.join(groups)}].flatten")
        lines.append(f"def reps{level} := keys{level}.map (row {level})")
    lines.append("end Classify.Keys")
    emit_lean((HERE/"classifyRows.lean"),"\n".join(lines)+"\n")
if __name__=='__main__':
    generate()
