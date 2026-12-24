# Research obligations

These items track limits of the toy experiments. They do not claim that a
paper milestone is complete.

- [ ] Replace unauthenticated toy votes with an evidence model that states and
  verifies authentication and the complete protocol context (proposal 7.1–7.2,
  9.1).
- [ ] Parameterize actionable quorum policy and membership. The current
  experiment uses four validators and a three-member threshold (1.2, 9.2).
- [ ] Model a collector over time, including identity-keyed state, protected
  state-token accounting, idempotent insertion, and at most one terminal result
  (9.1).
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
