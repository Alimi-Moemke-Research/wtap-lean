#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build Solution Challenge
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"],sep="\n")')
test "${#names[@]}" -eq 10
lake env leanexport Solution -- "${names[@]}" > "$work/solution.ndjson"
lake env leanexport Challenge -- "${names[@]}" > "$work/challenge.ndjson"
con-ron --verified --compare "$work/challenge.ndjson" "$work/solution.ndjson"
lean4lean --import "$work/solution.ndjson"
if [[ ${WTAP_NANODA:-0} == 1 ]]; then
  python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys
work = Path(sys.argv[1])
allowed = json.loads(Path("comparator.json").read_text())["permitted_axioms"]
assert sorted(allowed) == ["Classical.choice", "Quot.sound", "propext"]
config = dict(export_file_path=str(work / "solution.ndjson"), num_threads=2,
              stack_size_bytes=134217728, permitted_axioms=allowed,
              unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
              print_success_message=True, pp_declars=[], pp_to_stdout=True)
(work / "nanoda.json").write_text(json.dumps(config))
PY
  nanoda_bin "$work/nanoda.json"
fi
