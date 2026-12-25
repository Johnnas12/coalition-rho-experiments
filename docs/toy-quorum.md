# Toy quorum and fixed join

This experiment uses four validator identities and a quorum of at least three
distinct members. A certificate requires a vote from each listed quorum member
for the same block and round. [`Quorum.v`](../formal/rocq/Quorum.v) defines the
rule and proves the matching and mixed-vote examples.

## Derivation to process

[`Compiler.v`](../formal/rocq/Compiler.v) defines a small typed join
representation. A `QuorumDerivation` includes channels, their validator owners,
and a Rocq proof that the owners form a quorum. `compile_join` produces a join
process for a selected block and round.

The `compiled_join_sound` theorem proves that every witness admitted by the
modeled join condition has a certificate under the source quorum rule. This
holds for any `QuorumDerivation` in the toy model. The A, B, and C derivation
is one instance. Mixed votes cannot enable its X join.

[`Renderer.v`](../formal/rocq/Renderer.v) serializes the compiled join and
local test messages as Rholang text. [`Generate.v`](../formal/rocq/Generate.v)
selects matching and mixed messages. [`generate.sh`](../checks/generate.sh)
evaluates both Rocq expressions and writes the two process files.

The checked-in [matching](../processes/rholang/FixedJoin.rho) and
[mixed-vote](../processes/rholang/MixedVotes.rho) files are generated artifacts.
The [fixture check](../checks/fixed_join.sh) regenerates both files, checks
that they match, and runs them. Only the matching process emits a witness.

Run the Rocq checks from the repository root:

```bash
bash checks/proof.sh
```

Regenerate the Rholang files after a source change:

```bash
bash checks/generate.sh processes/rholang
```

Run the generated processes with a node checkout that has built `rholang-cli`:

```bash
RHOLANG_CLI="[NODE_REPO]/target/debug/rholang-cli" bash checks/fixed_join.sh
```

## Proof boundary

The model assumes that only the named validator can send on its channel. The
local examples do not authenticate validators. Rocq proves a property of the
join representation, not the Rholang interpreter. The renderer and its shell
extraction have no formal refinement proof. The runtime check covers two local
fixtures, not every execution or adversarial trace.

This experiment does not implement the proposal's restricted typed rho
language, protected state, effect contracts, or verified Rust lowering. The
toy quorum rule is not Casper finality.

## One-shot join transition model

[`Semantics.v`](../formal/rocq/Semantics.v) allows messages to arrive while
the join waits. A
matching set of messages can cause one witness emission. The join then enters
a terminal state. The proof shows that each emitted witness has a certificate
and that a run emits no more than one witness. These claims apply to the model,
not to every execution of the generated Rholang text.

## Coalition witness

[`CoalitionWitness.v`](../formal/rocq/CoalitionWitness.v) models the dependent
quorum-and-evidence shape in section 7.2 of the proposal. Each member of the
selected toy quorum has a concrete vote in the witness. The vote must match the
member, block, and round. `witness_has_certificate` proves that this witness
satisfies the existing toy certificate condition. The examples construct an
A/B/C witness for X and reject a witness with C's vote for Y.

This is a simplified witness type. Votes are unauthenticated toy records, and
the quorum proof and membership evidence are Rocq proof fields. The model does
not yet construct this witness through a rho join or prove local preservation,
renderer correctness, or runtime correspondence. The paper's other context
indices, resource discipline, and full coalition logic remain outside the model.

## Constructive readiness to witness

[`JoinWitness.v`](../formal/rocq/JoinWitness.v) defines `JoinReady` as a
constructive readiness condition. For each selected channel it provides a
matching message. `join_witness` uses that data to construct a
`CoalitionWitness`. Rocq checks that the result satisfies the toy certificate
condition, that a matching example selects C's vote, and that the mixed example
cannot satisfy `JoinReady`.

The witness records votes derived from all input messages. Its per-member
evidence identifies a matching vote, but the vote list is not restricted to
exactly the selected messages. This construction is not an atomic join
reduction, a proof of the paper's local preservation lemma, or a proof about
executed Rholang.

## Finite-pool quorum selection

[`DynamicCollector.v`](../formal/rocq/DynamicCollector.v) checks a fixed list
of candidate quorums for the existing four-validator, three-member toy rule.
It returns a `CoalitionWitness` when each member of a candidate has a matching
vote in the input pool. The result carries the input votes, which can include
unselected or duplicate votes. The witness evidence selects a matching vote
for each distinct quorum member.

Rocq checks the witness certificate and input-vote provenance. Computed
examples cover A/B/D without C, duplicate votes, and mismatched blocks and
rounds. The pool is a plain list of unauthenticated toy votes, not the paper's
authenticated, identity-keyed collector state. The candidate list and its
selection order are specific to this experiment. This snapshot function does
not model concurrent receipt, protected state, a one-shot result, or liveness.
The remaining obligations are tracked in [ToDos.md](ToDos.md).

## Stateful collector experiment

[`CollectorState.v`](../formal/rocq/CollectorState.v) models a collector as
`Collecting votes` or `Complete`. For a vote with the expected block and round,
it inserts a vote only if its validator is not already in the pool. It then
checks for a witness. On a result it enters `Complete`, and later calls return
no result. Wrong-context votes leave the pool unchanged.

Rocq proves the insertion properties and that an emission enters `Complete`.
It also proves that the next call cannot emit. An example computes a result for
A/B/D. This is a sequential, unauthenticated toy model. It does not establish
invariants over arbitrary complete runs, model protected rho state tokens or
concurrent execution, or prove liveness. `Collecting` accepts any initial list,
so its insertion property alone does not establish that an arbitrary initial
pool has distinct identities. These obligations remain in [ToDos.md](ToDos.md).

## Context and verification boundary

[`ContextCollector.v`](../formal/rocq/ContextCollector.v) models the proposal's
shard, epoch, instance, round, phase, protocol version, and configuration
context. Their identifiers are toy values, not a canonical wire format. A raw
statement contains a claimed validator, context, and block value.

The collector receives an abstract verifier and an authentication predicate.
Its soundness assumption says that every accepted verification result satisfies
that predicate. The admission gate requires verification success and checks
the entire expected context and block value before storing an evidence item.
The pool's item type records these conditions. Rocq proves that a context
mismatch leaves the collector state unchanged and checks examples with different
epochs, instances, and phases.

The context collector emits a `ContextWitness` with a quorum and a concrete
accepted evidence item for every member. Rocq proves that the selected evidence
belongs to the witness pool and has the expected identity, context, and value.
It also proves that an emitted witness uses the collector's actual updated pool.

The example verifier accepts every input and its authentication predicate is
`True`. It is only a computation fixture and establishes no real identity or
signature property. Authentication claims depend on the abstract verifier's
soundness assumption. The code does not yet prove a runtime verifier contract
or implement canonical signed messages. These obligations remain in
[ToDos.md](ToDos.md).

## Finite collector runs

[`CollectorRuns.v`](../formal/rocq/CollectorRuns.v) connects individual
`context_receive` steps into finite input sequences. Rocq proves that a run
exists for each finite sequence and emits at most one witness. It also proves
that a pool with distinct validator identities remains distinct in every
reachable collecting state, including runs starting from an empty pool.

[`CollectorProvenance.v`](../formal/rocq/CollectorProvenance.v) proves that,
for a finite run starting from an empty pool, every item in an emitted witness
pool came from the input sequence. It derives the same property for the evidence
selected for each quorum member. [`CollectorPrefixes.v`](../formal/rocq/CollectorPrefixes.v)
strengthens this result. It identifies the input that triggers emission and
proves that every witness-pool item was received earlier or in that input. A
corollary states the property for each selected quorum member.

These proofs use the sequential toy transition and the abstract verifier
contract. They do not model concurrent rho execution, establish liveness, or
verify a real authentication mechanism. The terminal state does not retain the
pool.
