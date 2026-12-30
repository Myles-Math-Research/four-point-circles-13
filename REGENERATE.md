# Optional source regeneration

The Lean proof starts from the included Lean texts. Regeneration is a separate operation. Work in a disposable directory and compare results against the original release. Some programs write files when imported. Use Python 3.10 or later with assertions enabled and preserve the original bytes. Some original files have CRLF or mixed line endings. The [comparison tool](tools/compare_generated.py) distinguishes line-ending differences from changes in content. Commands below assume Linux. The external discovery calculations used SymPy 1.14.0 and SageMath 9.5.

```sh
RELEASE_INDEX="$PWD/FILES.json"
python3 -B build.py stage --out ../circle-regeneration
cd ../circle-regeneration/src
```

This places all source files, including the helper scripts and Lean templates, in a single directory. All subsequent commands use that working directory. Each block describes a specific route. Regenerating all tables is unnecessary for proof replay.

## Original combinations and charts

The three supplied classification tables are indexed by row number. Start from the included graph6 file or recreate it with the first command below. The table order must be preserved for all downstream references.

```sh
nauty-geng -q -d1 12 6:12 | python3 -B classify_leaves.py > classify_leaves.g6
g++ -O3 -std=c++17 -Wall classify.cpp -o classify.bin
./classify.bin 18 20 < classify_leaves.g6
python3 -B classify_verify.py
```

The exact chart lists can be checked directly by `python3 -B audit_replay.py`. To rediscover the chart candidates from the classification tables with SymPy, run the next three commands. The first two scripts require explicit level arguments.

```sh
python3 -B audit_algebra.py 20 19 18
python3 -B audit_bivar.py 20 19 18
python3 -B audit_exact.py
```

Preserve the empty files `audit19_bi.jsonl`, `audit20_bi.jsonl`, `audit20_uni.jsonl`, `audit20_exact.jsonl` and `orchard20.orientation.keep`. Empty lists are meaningful input.

## Classification and exclusion tables

```sh
for s in classify20_cases classifyKernelGen classifyRows classifyPackGen classifyValidGen classifyTermBuild orchard_batch
do
  python3 -B "$s.py" --check || exit 1
done
```

Each of these programs regenerates its outputs when run without `--check`. The classification at level 20 reads `classifyPerms.lean` as text. Additional tables use these commands.

```sh
python3 -B orchard_orientation.py
python3 -B orchard_mk20.py
python3 -B orchard_leaves.py --emit
python3 -B audit_rows.py
python3 -B audit_rows.py --native
python3 -B audit_retained.py
python3 -B audit_generate.py
python3 -B audit_integrity.py --native
python3 -B exactPositive.py
python3 -B exactProducts.py
```

The integrity check compares the current source tables. The optional `--logs` mode would require separate build logs and is outside this source release.

## Projection and matching tables

```sh
for s in search_k4 search_cases search_orbit search_forced search_realized
do
  python3 -B "$s.py" || exit 1
done
python3 -B sources_pairs.py --write
python3 -B sources_tables_lean.py --write
python3 -B two_centers_data.py --write
python3 -B CirclesSync.py
python3 -B CirclesMap.py
python3 -B sources_mod_data.py --write
python3 -B sources_mod_kernel.py --write
python3 -B search_pack.py
python3 -B exactReduced.py
```

For `sources_pairs.py`, `sources_tables_lean.py`, `two_centers_data.py` and `sources_mod_data.py`, omitting `--write` selects comparison mode. The portable `sources_mod_kernel.py` only writes the 45 chunk modules and their final assembly. It reads the retained labels in `CirclesSync.jsonl`. Its four emission functions are preserved. The search packer additionally reads `TwoCentersFF.lean` as text.

```sh
for s in compat_frames compat_inverse compat_polys compat_jtable compat_tags search_jcases compat_dd \
         compat_extract compat_batch compat_route compat_ids compat_triangular \
         global_rules global_sym global_cuts global_live global_links exactFF exactFFBridge
do
  python3 -B "$s.py" || exit 1
done
```

Some fast proof files serve as templates for generating pure-kernel modules. Keep all supplied Lean sources in the scratch workspace during regeneration. The two modes compile as separate import graphs.

## Optional mask ledger and further checks

The supplied `compat_masks.jsonl` is sufficient for `python3 -B compat_masks.py`. To rediscover these masks run `sage -python -B compat_full.py --fresh` first. The same computation recreates `compat_records.jsonl` for the separate test `python3 -B sources_pair51.py`.

For two isolated Lean checks use `bash exact-replay.sh --all` and `bash exactTestReplay.sh` in the scratch tree. Both require Lean 4.36.0. These checks exercise selected lemmas and controls.

## Compare generated text with the release

The following standard-library snippet compares all 946 core Lean sources byte for byte. Use the same shell session as the staging command, or set `RELEASE_INDEX` to the absolute path of the original `FILES.json`.

```sh
python3 -B - "$RELEASE_INDEX" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import sys
rows = json.loads(Path(sys.argv[1]).read_text(encoding='utf8'))['files']
core = {Path(k).name: v['sha256'] for k, v in rows.items() if 'roots' in v}
assert len(core) == 946
changed = [n for n, digest in core.items() if sha256(Path(n).read_bytes()).hexdigest() != digest]
if changed:
    raise SystemExit('Differences: ' + ', '.join(changed))
print('All 946 Lean files agree.')
PY
```

Any difference needs investigation before relying on regenerated files. A fresh Lean replay checks the supplied proof independently of the generators.
