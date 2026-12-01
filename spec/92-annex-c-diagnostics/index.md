---
id: sec-annex-c-diagnostics
title: "Annex C (normative): Diagnostics"
---

This annex specifies compile diagnostics that are not owned by the chapter of a single construct.

- [[ref:sec-a11y-diagnostics]] specifies the **accessibility diagnostics**: the compile warnings whose codes start with `a11y_`. They are emitted while the compiler analyzes the elements of a component's template, and depend only on the element, its attributes, its children and its ancestors.

Every diagnostic in this annex is a compile **warning**: it never causes compilation to fail, and it never changes the generated component. Whether a warning is reported is subject to `svelte-ignore` comments ([[ref:sec-svelte-ignore]]) and to the `warningFilter` compile option ([[ref:sec-compile-options]]), exactly as for every other compile warning. Codes are normative; message texts are implementation-defined ([[ref:sec-annex-e-annex-c-diagnostics]]).
