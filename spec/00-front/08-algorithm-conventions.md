---
id: sec-algorithm-conventions
title: Algorithm conventions
---

Static and runtime semantics are specified by algorithms, in the manner of ECMA-262 clause 5.2. An algorithm defines behavior only through its observable effects ([[ref:sec-observable-behavior]]): an implementation may use any technique that produces the same observable behavior.

## Abstract operations {#sec-abstract-operations}

An **abstract operation** is a named algorithm with parameters, written `OperationName(a, b)`. Its name is PascalCase. Each abstract operation is defined in exactly one place, under a heading of the form `OperationName ( a, b )` with its own clause id, and is referred to elsewhere by name with a cross reference. Abstract operations of ECMA-262 (for example SameValue, SameValueZero, ToString, Call, IsCallable, Get, CreateDataProperty) are used with their ECMA-262 meaning and are not redefined. Operations of the DOM and HTML standards are referred to by the names those standards use, with links.

Algorithms are written in fenced `algorithm` blocks, or as numbered lists. The first line of an `algorithm` block is the operation's signature; the following lines are its numbered steps. Sub-steps are lettered, and their sub-steps use lower-case roman numerals, as in ECMA-262.

> EXAMPLE: An algorithm in this notation (informative):
>
> ```algorithm
> ExampleCountItems(list)
> 1. Let count be 0.
> 2. For each element item of list, do
>    a. If item is not undefined, set count to count + 1.
> 3. Return count.
> ```

**Syntax-directed operations** (operations defined per production, such as the evaluation of a block) are written as abstract operations that take a node of the abstract syntax as their first parameter, with a definition for each kind of node they apply to.

## Steps {#sec-algorithm-steps}

The following step forms are used:

- "Let *x* be *value*." introduces the alias *x*. Aliases are immutable unless set.
- "Set *x* to *value*." changes the value of an existing alias or field.
- "If *condition*, then" followed by sub-steps, optionally with "Else," or "Else if *condition*, then".
- "For each element *e* of *list*, do" iterates in list order. "Repeat," repeats its sub-steps until a step returns or exits the loop; "Repeat, while *condition*," checks the condition before each iteration.
- "Return *value*." ends the algorithm with a normal completion whose value is *value*. "Return unused." ends an algorithm that has no result value.
- "Perform *OperationName*(...)." calls an operation for its effects and discards a normal result.
- "Assert: *condition*." states an invariant that always holds at that point if the rest of this document is followed. An assertion is not a check: an implementation does not need to evaluate it, and no requirement follows from it.

Values are those of ECMA-262 (ECMAScript language values, and the specification types List and Record). A List is written « a, b »; a Record is written `{ [[Field]]: value }`. The internal fields of the abstract reactivity model (sources, deriveds, effects, batches) are Records defined by [[ref:sec-reactivity]].

## Completions and the ? and ! shorthands {#sec-algorithm-completions}

Algorithms return **completion records** as in ECMA-262 ([Completion Record](https://tc39.es/ecma262/2025/#sec-completion-record-specification-type)): a normal completion carries a value; a throw completion carries an ECMAScript value being thrown. Steps that call user code (an expression of the template, an effect function, a teardown function, an event handler) can produce throw completions.

- `? OperationName(...)`: if the result is a throw completion, return it from the current algorithm immediately (the exception propagates); otherwise use its value.
- `! OperationName(...)`: the result is asserted to be a normal completion; use its value.
- "Throw a **compile error** with code `c`" ends compilation with the compile error `c` ([[ref:sec-diagnostic-codes]]). It is used only in static semantics.
- "Emit a **compile warning** with code `c`" records the warning `c` and continues.
- "Throw a **runtime error** with code `c`" returns a throw completion whose value is an error object that carries the code `c` ([[ref:sec-diagnostic-codes-runtime-errors]]).
- "Emit a **runtime warning** with code `c`" emits the warning `c` ([[ref:sec-diagnostic-codes-runtime-warnings]]) and continues.

Where an algorithm states that an exception is **reported** rather than propagated, the specified handling (for example, an error boundary of [[ref:sec-special-elements]]) applies; absent such handling, the exception is rethrown from the place the runtime specifies.

## Static semantics and early errors {#sec-algorithm-early-errors}

"Static semantics: early errors" sub-clauses are lists of rules of the form "It is a compile error with code `c` if *condition*". Every such rule is checked for every matching construct of a component before any of the component's code runs; if any rule applies, the component is rejected ([[ref:conformance.compiler.reject]]). "Static semantics: warnings" sub-clauses have rules of the form "Emit a compile warning with code `c` if *condition*".

## Runtime semantics {#sec-algorithm-runtime-semantics}

"Runtime semantics: client" sub-clauses describe what the code compiled with `generate: 'client'` does when run against the runtime; "Runtime semantics: server" sub-clauses describe the code compiled with `generate: 'server'`. Where the two do not differ observably, a single description applies to both. Runtime semantics use the reactivity vocabulary of [[ref:sec-reactivity]]: `CreateSource`, `CreateDerived`, `Get`, `Set`, `Untrack`, `CreateEffect`, `DestroyEffect`, `PauseEffect`, `ResumeEffect`, `CurrentBatch`, `ScheduleEffect`, `Flush`, `InstantiateComponent`, `CurrentComponentContext` and `CreateStateProxy`.
