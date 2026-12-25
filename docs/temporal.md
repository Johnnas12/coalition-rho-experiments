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
to node execution. It does not yet model eventuality, always, fixed points,
or the full three-valued denotational semantics. It does not prove liveness.
