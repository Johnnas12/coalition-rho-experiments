# Research obligations

These items track limits of the toy experiments. They do not claim that a
paper milestone is complete.

- [ ] Mechanize the paper's logic foundation: spatial and temporal modalities,
  fixed points, labelled inference, and soundness (sections 2–5, 16.1).
  `Truth.v`, `TruthConnectives.v`, and `Propositional.v` model a propositional
  fragment. `Frames.v` defines frames and labelled evaluation; `ToyFrame.v`
  supplies one example. `Spatial.v` defines spatial threshold clauses. Prove
  `Spatial.v` also defines tomorrow and yesterday (section 6.1). `Temporal.v`
  proves strict-future fixed-point properties for stage predicates (section 6.2).
  Extend these results to full context valuations. Prove
  the rules relate to three-valued denotational semantics, extend the syntax to
  connectives over modal formulas, and cross-check the remaining operators.
- [ ] Prove the general relationship between `ToyFrame.v` opens and the
  existing list-based `quorum` predicate, including assumptions needed for
  constructive reasoning about set membership.
- [ ] Connect threshold-labelled evidence to the collector and prove the
  required realization properties (sections 7–10).
- [ ] Connect the abstract authentication predicate and verifier to a verified
  runtime boundary, including concrete encoding and the full signed context
  (proposal 7.1–7.2, 9.1). `ContextCollector.v` assumes verifier soundness;
  its toy verifier proves no real authentication. The context witness carries
  accepted evidence, but no real verification or signed-message implementation.
- [ ] Parameterize actionable quorum policy and membership. The current
  experiment uses four validators and a three-member threshold (1.2, 9.2).
- [ ] Extend the toy state transition model to authenticated identity-keyed
  state and prove invariants across complete runs. Model protected state-token
  accounting and its relationship to the rho collector (9.1).
  `CollectorRuns.v` proves finite-run uniqueness and at-most-one emission.
  `CollectorProvenance.v` proves input provenance from an empty start.
  `CollectorPrefixes.v` strengthens this to inputs received by the emission
  step. Model protected state tokens and concurrent execution.
- [ ] Establish conditional progress for the collector under explicit fairness,
  availability, and resource assumptions (9.1–9.2, 10.1). `CollectorTemporal.v`
  proves three distinct toy inputs emit in any order, with finite gaps containing
  idle stages, wrong-context inputs, or duplicates under stated readiness
  conditions. An invariant establishes the readiness condition for empty-start
  traces and the progress theorem uses it. The theorem also covers rejected
  inputs. `CollectorAccepted.v` proves a new admitted validator is recorded
  or causes emission. Prove selector completeness and track accepted evidence
  across traces to cover arbitrary interleavings. Model delivery and fairness.
- [ ] Prove the fixed join's local preservation and relate the process model to
  generated Rholang and its runtime. Include atomicity and extraction fidelity
  (8, 10, 15.2).
- [ ] Address the remaining typed rho calculus, full source logic, realization
  adequacy, Rust lowering, and admission obligations (7, 10, 15–16).
- [ ] Prove completeness of the toy candidate enumeration or replace it with a
  certified policy decision procedure. The current examples do not prove that
  every eligible toy pool yields a result (9.2).
