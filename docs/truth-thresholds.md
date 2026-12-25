# Three-valued thresholds

This experiment follows sections 2.2 and 3.1 of the proof-carrying consensus
proposal. [`Truth.v`](../formal/rocq/Truth.v) models the ordered values
`TruthF < TruthB < TruthT` and the thresholds `ThresholdB` and `ThresholdT`.

| Value | At least B | At least T |
|---|---:|---:|
| `TruthF` | false | false |
| `TruthB` | true | false |
| `TruthT` | true | true |

`holds_at` expresses a threshold claim. `threshold_bits` computes its two-bit
encoding. Rocq checks that each bit agrees with its threshold claim and that
meeting the T threshold implies meeting the B threshold. It also checks that
this implication cannot be reversed: `TruthB` meets B but does not meet T.

The B threshold is designated validity in the proposal. It is not, by itself,
definite truth or a claim that a process has crashed. The example uses a known
value; inability to prove the T threshold is not a proof of its negation.

[`TruthConnectives.v`](../formal/rocq/TruthConnectives.v) defines conjunction
as the minimum and disjunction as the maximum of the ordered values. Negation
reverses the order and leaves B unchanged. The exact-true test returns T only
for T and returns F for B and F. Rocq checks these definitions against the
threshold translations in section 3.2 of the proposal for every truth value
and both thresholds.

These files do not yet model formulas, labelled contexts, coalition modalities,
frames, or the paper's logical soundness theorem. They do not yet connect the
thresholds to the collector. Those tasks remain in [ToDos.md](ToDos.md).
