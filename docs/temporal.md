# Temporal threshold rules

The proposal defines logical stages in section 6.1. `Spatial.v` adds two
operators to the existing formula type:

- `Tomorrow φ` checks `φ` at the next stage.
- `Yesterday φ` checks `φ` at the previous stage. At stage zero, it fails at
  both modeled thresholds, which represents the truth value `f`.

Each rule keeps the participant, open, and threshold. The model proves the
stage rules for every formula in this fragment. It also checks examples with a
valuation that changes between stages.

These stages do not represent wall-clock time. The model does not relate them
to node execution. It does not yet model general fixed points or the full three-valued
denotational semantics. It does not prove liveness.

## Strict-future fixed points

`Temporal.v` models eventuality at a threshold as a future stage where the
threshold holds. It models always as every future stage satisfying that
threshold. Both exclude the current stage.

For predicates on natural-number stages, the development proves the unfolding
rules and the least and greatest properties of the paper's two functionals.
The formula wrappers use the existing threshold interpretation and keep the
participant and open fixed. Examples check strictness and a missing future
stage. These results cover stage predicates, not the general fixed-point logic
on three-valued context valuations. They do not prove node progress or the
realization of stages by an execution.
