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

The propositional model does not yet cover coalition modalities or the paper's
logical soundness theorem. [`Frames.v`](../formal/rocq/Frames.v) adds labelled
contexts and propositional evaluation at a label. The thresholds are not yet
connected to the collector. See [ToDos.md](ToDos.md) for the remaining work.

## Propositional formulas

[`Propositional.v`](../formal/rocq/Propositional.v) adds a finite formula
syntax with atomic identifiers, truth constants, conjunction, disjunction,
negation, and the exact-true test. Natural numbers are toy atom identifiers.
Conjunction is explicit syntax for this experiment; the proposal treats it as
a derived operator.

A valuation supplies a truth value for each atom. `evaluate` computes the
formula's truth value. `threshold_meaning` interprets the formula recursively
at one threshold using the translations in section 3.2. Rocq proves that the
two interpretations agree for every formula in this fragment and for both
thresholds. An example evaluates `A ∧ ¬B` to B when A is T and B is B.

This is a truth-functional equivalence theorem, not a proof of soundness for
the paper's labelled calculus. Atomic arguments, equality, spatial and temporal
modalities, fixed points, labels, and frame semantics remain to be modeled.
