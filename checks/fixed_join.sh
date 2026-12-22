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

matching_output="$("$rholang_cli" --quiet \
  --data-dir "$fixture_root/matching" \
  "$repo_root/processes/rholang/FixedJoin.rho")"
mixed_output="$("$rholang_cli" --quiet \
  --data-dir "$fixture_root/mixed" \
  "$repo_root/processes/rholang/MixedVotes.rho")"

witness='("join_witness", "X", 0, "A", "B", "C")'
if [[ "$(grep -Fxc "$witness" <<< "$matching_output" || true)" != 1 ]]; then
  printf 'Expected one fixed-join witness.\n' >&2
  exit 1
fi
if grep -Fq 'join_witness' <<< "$mixed_output"; then
  printf 'Mixed votes emitted a fixed-join witness.\n' >&2
  exit 1
fi

printf 'Fixed join produced one witness; mixed votes produced none.\n'
