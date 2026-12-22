#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
rholang_cli="${RHOLANG_CLI:-rholang-cli}"
if ! command -v "$rholang_cli" >/dev/null 2>&1; then
  printf 'Set RHOLANG_CLI to the rholang-cli executable.\n' >&2
  exit 1
fi
fixture_root="$(mktemp -d)"
trap 'rm -rf "$fixture_root"' EXIT
bash "$repo_root/checks/generate.sh" "$fixture_root/generated"
for fixture in FixedJoin MixedVotes; do
  if ! cmp -s "$repo_root/processes/rholang/$fixture.rho" \
      "$fixture_root/generated/$fixture.rho"; then
    printf '%s.rho differs from the Rocq-generated process.\n' "$fixture" >&2
    exit 1
  fi
done

matching_output="$("$rholang_cli" --quiet \
  --data-dir "$fixture_root/matching" \
  "$fixture_root/generated/FixedJoin.rho")"
mixed_output="$("$rholang_cli" --quiet \
  --data-dir "$fixture_root/mixed" \
  "$fixture_root/generated/MixedVotes.rho")"

witness='("join_witness", "X", 0, "A", "B", "C")'
if [[ "$(grep -Fxc "$witness" <<< "$matching_output" || true)" != 1 ]]; then
  printf 'Expected one fixed-join witness.\n' >&2
  exit 1
fi
if grep -Fq 'join_witness' <<< "$mixed_output"; then
  printf 'Mixed votes emitted a fixed-join witness.\n' >&2
  exit 1
fi

printf 'Generated fixed join produced one witness; mixed votes produced none.\n'
