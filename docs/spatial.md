# Spatial threshold rules

The proposal defines spatial modalities in sections 2.2 and 3.4. `Spatial.v`
models their threshold clauses as propositions. It uses the existing frame,
label valuation, and propositional fragment.

For a formula `φ` at a threshold, the model states:

- `SomeMember φ`: some member of the current open satisfies `φ`.
- `EveryMember φ`: every member of the current open satisfies `φ`.
- `SomeOpen φ`: some actionable open satisfies `φ`.
- `EveryOpen φ`: every actionable open satisfies `φ`.

A member is evaluated in the same open that the modality selected. The stage
also stays the same. The observer need not belong to the selected open.

`coalition φ` combines `SomeOpen` and `EveryMember`. `distributed φ` combines
`EveryOpen` and `SomeMember`. The characterization theorems make their different
quantifier order explicit. The model also proves that the definite threshold
implies the designated threshold and that a coalition claim does not depend on
the observer. An example checks a coalition claim from outside the current open.

## Limits

The threshold clauses are definitions. The model does not yet prove that they
match the proposal's full three-valued denotational semantics. It does not
provide labelled inference rules or a realization proof. The syntax permits
nested spatial modalities over propositional formulas, but does not yet permit
propositional connectives around spatial formulas. The temporal operators are described in `temporal.md`. Fixed-point temporal
operators are absent. These propositions do not implement a runtime collector or prove
that evidence is authenticated.
