# Research obligations

These items track limits of the toy experiments. They do not claim that a
paper milestone is complete.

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
  `CollectorProvenance.v` proves that emitted evidence appears somewhere in
  the input sequence from an empty start. Prove the stronger prefix property
  that evidence arrived before emission. Model protected state tokens and
  concurrent execution.
- [ ] Establish conditional progress for the collector under explicit fairness,
  availability, and resource assumptions (9.1–9.2, 10.1).
- [ ] Prove the fixed join's local preservation and relate the process model to
  generated Rholang and its runtime. Include atomicity and extraction fidelity
  (8, 10, 15.2).
- [ ] Address the remaining typed rho calculus, full source logic, realization
  adequacy, Rust lowering, and admission obligations (7, 10, 15–16).
- [ ] Prove completeness of the toy candidate enumeration or replace it with a
  certified policy decision procedure. The current examples do not prove that
  every eligible toy pool yields a result (9.2).
