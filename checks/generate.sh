#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
output_dir="${1:?Provide an output directory.}"
output_dir="${output_dir%/}"
cd "$repo_root"
bash checks/proof.sh >/dev/null
rendered="$(opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Generate.v)"
mapfile -t programs < <(printf '%s\n' "$rendered" | sed -n 's/^     = "\(.*\)"$/\1/p' | sed 's/""/"/g')
if [[ "${#programs[@]}" -ne 2 ]]; then
  printf 'Rocq did not render two process fixtures.\n' >&2
  exit 1
fi
mkdir -p "$output_dir"
printf '%s\n' "${programs[0]}" > "$output_dir/FixedJoin.rho"
printf '%s\n' "${programs[1]}" > "$output_dir/MixedVotes.rho"
printf 'Generated %s/FixedJoin.rho and %s/MixedVotes.rho\n' "$output_dir" "$output_dir"
