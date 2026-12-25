# Frames and labelled evaluation

This experiment follows sections 2.1–2.2 of the proof-carrying consensus
proposal. [`Frames.v`](../formal/rocq/Frames.v) represents participants as a
nonempty finite type with a duplicate-free enumeration. A participant set is a
predicate. A frame's open-set predicate must respect extensional equality,
include the empty and full sets, and be closed under arbitrary unions. An
open is actionable when it has at least one member.

A label contains a logical stage, a participant, and an actionable open. The
label does not require the participant to belong to that open. `nonmember_label`
checks this with a concrete example. Atomic valuations receive the stage,
participant, open, and toy atom identifier. They must assign the same value to
extensionally equal opens. `evaluate_at` uses such a valuation to evaluate the
existing propositional fragment at a label. Rocq checks its threshold
interpretation against evaluation.

The frame record represents its conditions as proof obligations. The negative
examples show that a family lacking the full set, or one not closed under
unions, cannot satisfy those obligations. These examples are not a complete
frame-validation algorithm.

[`ToyFrame.v`](../formal/rocq/ToyFrame.v) provides a separate four-validator
example: an open set is empty or contains at least three distinct validators.
Rocq checks that A/B/D is actionable and A/B alone is not open. It also checks
that actionable opens A/B/C and A/B/D can intersect in a non-open set. This
illustrates why the paper does not require intersection closure. The example's
relationship to the existing list-based `quorum` predicate is not yet proved
in general.

The model does not yet define the paper's spatial modalities, temporal
operators, fixed points, or labelled inference rules. Its frame conditions are
not a real-network membership or authentication check. See [ToDos.md](ToDos.md)
for the remaining obligations.
