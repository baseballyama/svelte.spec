# Lean proofs of the reactivity model (Annex D.1)

A Lean 4 model of the reactivity machine of `spec/07-reactivity`, with machine-checked
proofs. The model, the mapping from spec operations to Lean definitions, the theorems and
the simplifications are described in `spec/93-annex-d-formal/01-lean.md`.

```sh
lake build --wfail     # check all proofs; Axioms.lean fails the build on sorry or non-standard axioms
lake env leanchecker   # re-check with the kernel checker
```

The toolchain is pinned in `lean-toolchain`; there are no dependencies.
