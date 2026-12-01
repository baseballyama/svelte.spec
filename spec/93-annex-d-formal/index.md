---
id: sec-annex-d
title: "Annex D (informative): Formal models"
---

This annex describes two formal models of the core reactivity semantics of [[ref:sec-reactivity]] and [[ref:sec-derived-effects]]. They are informative: the normative definitions are the abstract operations of those chapters, and nothing in this annex adds a requirement. The models exist to check the specification itself: that its algorithms have the properties the prose claims for them (consistency, memoization, termination), and that they describe what the reference implementation does.

The two models complement each other:

- **D.1, Lean proofs** ([[ref:sec-annex-d-lean]]). A model of signals, deriveds, effects, the dependency graph, Set, Get, IsDirty, UpdateDerived and Flush in the [Lean 4](https://lean-lang.org/) proof assistant, in `formal/lean`, with machine-checked proofs of their main properties for every acyclic dependency graph and every reachable state. The proofs cover all programs, but the model abstracts over values and leaves out parts of the machine (the effect tree, batches of async work, teardowns, connection), which the clause lists.
- **D.2, executable model** ([[ref:sec-annex-d-model]]). An executable reference model of the reactivity algorithms in JavaScript, in `formal/model`, that follows the same abstract operations step by step and is differentially tested against the reference runtime on generated programs. It covers more of the machine than the Lean model, and checks it against the reference implementation, but only on the programs it tests.

Each model names, next to each of its definitions, the clause ids of the operations it models, so that a change to an algorithm in the body of this document can be traced to the parts of the models that must change with it.
