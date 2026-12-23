# Coalition rho experiments: working rules

## Source and scope

Use the [proof-carrying consensus proposal](https://raw.githubusercontent.com/F1R3FLY-io/publications/d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c/consensus-types/F1R3FLY_Proof_Carrying_Consensus_Proposal.pdf)
at repository revision `d7c3ef0fd189774a4f67377c0ae3ea001ee85f4c` as the
reference for this work. It is a discussion draft and a research proposal. Its
realization, compiler refinement, and admission theorems are targets, not
completed results (abstract and sections 10, 15, and 17).

Before implementing a paper-derived feature, identify the relevant section and
its assumptions. Do not present an interpretation, simplification, or open
question as a rule established by the paper. Do not introduce a design that the
paper does not propose unless the user explicitly requests or approves it.
When the paper leaves a choice open, identify the choice and discuss it with
the user before treating either option as the target architecture.

## Paper architecture

The proposal's Figure 1 and sections 1.1 and 10 describe two linked boundaries:
realization of a theory by a process, and binding the executable to its proof.
The target chain is:

1. A coalition theory and host contract, including quorum, fault, and progress
   assumptions.
2. A checked derivation combining semantic proof with constructive realization.
3. A typed rho witness, together with a proof certificate for its invariants and
   realization adequacy.
4. Certified Rust lowering with trace refinement and effect authorization.
5. Shard admission that binds the proof, code, policy, and configuration.

The source logic is the revised Gabbay–Zanolini three-valued fixpoint quorum
logic. Preserve its truth tables, labels, and quantifier scopes. Treat quorum
policy, membership, phase, fault model, and timing assumptions as parameters
(sections 1.2 and 2). A classical existential truth proof alone does not produce
an executable quorum witness (sections 1.1 and 7.2).

The proposed typed rho fragment includes joins, state, effects, and resource
contexts. Its typing judgment expresses partial correctness. Linear or affine
resources require explicit accounting (section 7). The proposal does not imply
a change to the runtime's reduction semantics (section 14). Do not assume that
the existing runtime already meets the proposal's obligations.

A fixed join may wait indefinitely. The proposed dynamic collector constructs
an actionable quorum witness from authenticated, indexed, distinct evidence.
Its safety and progress obligations are separate (section 9). Do not equate a
missing response with evidence that a participant failed (section 7.1).

The trace-to-model abstraction is protocol-specific. The realization adequacy
target relates every admissible safety trace to a model of the relevant theory
axioms. Progress requires the stated fairness and liveness assumptions (section
10.1). Preserve the distinction between safety and conditional liveness.

The proposed lowering must account for join behavior, protected state, effects,
recovery, progress, and resource bounds (section 15.2). Admission checks the
required claims and binds the exact artifact and configuration. It rejects
unsupported transformations and unapproved assumptions (section 15.3).
A protocol implementation certificate and a per-decision quorum certificate
are distinct (section 15.3).

Use the paper's staged plan and exit criteria when selecting production
milestones (section 16.1). Keep its mandatory negative controls visible when
their corresponding features are implemented (section 16.2).

## Status of this repository

These statements describe the current local experiment, not completed paper
milestones:

- `Quorum.v` defines a toy quorum with at least three distinct validators. It
  is not the full three-valued coalition logic.
- `Compiler.v` maps a toy quorum derivation to a join representation. The
  representation is not the proposal's full typed rho calculus.
- `Renderer.v` generates Rholang text. A formal proof of renderer refinement
  or extraction fidelity is not present.
- `Semantics.v` proves properties of an abstract join transition model. It does
  not prove that the generated Rholang or the Rust runtime follows that model.
- The fixed-join checks cover local examples. The model assumes channel
  ownership and does not authenticate validators.
- Certified Rust lowering and proof-carrying admission are not implemented.

## Local working rules

These rules govern this repository and are not claims about the paper:

- Identify the property, assumptions, source section, and proof boundary before
  each change. Keep the change reviewable and explain it to the user.
- Report what is machine-checked, what is tested, and what remains assumed.
  Tests cover the executions they run; they are not universal proofs.
- Do not use `Admitted`, new axioms, or unproved assumptions without explicitly
  identifying them and explaining their effect on the result.
- Preserve the original material in `python-sanity/` unless the user asks to
  change it.
- Run the Rocq proof check after proof changes. Run relevant generation and
  Rholang checks after changes to generated processes or the renderer.
- Report actual command results. Do not claim that a check passed if it was not run.
- Do not commit, push, publish, or contact others without explicit user consent.
