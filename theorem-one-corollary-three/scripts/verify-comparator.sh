#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
config=$(mktemp "${TMPDIR:-/tmp}/palomar-division-complexity.XXXXXX.json")
trap 'rm -f -- "$config"' EXIT

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --con-ron ) ]]; then
  echo 'Usage: verify-comparator.sh [--con-ron]' >&2
  exit 2
fi

python3 - "$config" "$prefix" "${1:-}" <<'PY'
import json
from pathlib import Path
import sys

destination, prefix, extra_kernel = sys.argv[1:]
bin_dir = Path(prefix) / 'bin'
config = json.loads(Path('comparator.json').read_text(encoding='utf-8'))
kernel_names = {'nanoda': 'nanoda_bin'}
if extra_kernel == '--con-ron':
    kernel_names['con-ron'] = 'con-ron'
for executable in kernel_names.values():
    if not (bin_dir / executable).is_file():
        raise SystemExit(f'Missing bundled checker: {bin_dir / executable}')
config['external_kernels'] = {
    name: [str(bin_dir / executable)] for name, executable in kernel_names.items()
}
Path(destination).write_text(json.dumps(config) + '\n', encoding='utf-8')
PY

lake comparator --config "$config"
