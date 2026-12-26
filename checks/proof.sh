#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Truth.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/TruthConnectives.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Propositional.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Frames.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Spatial.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Temporal.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Quorum.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/ToyFrame.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CoalitionWitness.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Compiler.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/JoinWitness.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/DynamicCollector.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorState.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/ContextCollector.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorAccepted.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorRuns.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorTemporal.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorProvenance.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/CollectorPrefixes.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Semantics.v
opam exec -- rocq compile -Q formal/rocq Coalition formal/rocq/Renderer.v
printf 'Truth, frames, quorum, collector, compiler, and semantics proofs passed.\n'
