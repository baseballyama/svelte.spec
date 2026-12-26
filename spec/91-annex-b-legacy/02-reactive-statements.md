---
id: sec-legacy-reactive-declarations
title: Reactive statements
---

A **reactive statement** is a statement of the instance script of a legacy component that runs again whenever the values it depends on change.

## Syntax {#sec-legacy-reactive-syntax}

A reactive statement is an ECMAScript `LabelledStatement` ([ECMA-262 §14.13](https://tc39.es/ecma262/#sec-labelled-statements)) whose label is `$` and which is a direct element of the body of the instance script (the top level of the program, not nested in a block, function or other statement). Its **body** is the labelled statement's `Statement` (an expression statement, a block, an `if` statement, ...). No grammar production is added: the instance script is parsed by `@Program` ([[ref:sec-external-nonterminals]]).

```js
let count = 0;
$: doubled = count * 2;
$: if (doubled > 10) console.log('big');
```

A labelled statement with label `$` that is not a direct element of the body of the instance script (inside a function or block, or in the module script) is an ordinary labelled statement.

A reactive statement has a scope of its own ([[ref:sec-scope-tree]]): a `var` declaration inside it is not visible outside the statement.

## Static semantics: early errors {#sec-legacy-reactive-early-errors}

In runes mode, a reactive statement is a compile error with code `legacy_reactive_statement_invalid` ([[ref:mode.runes.reactive-statement]]).

- [[req:legacy.reactive.runes-invalid]] In runes mode, a statement labelled `$` that is not at the top level of the instance script MUST NOT be an error; it is an ordinary labelled statement.
- [[req:legacy.reactive.cycle]] It is a compile error with code `reactive_declaration_cycle` if the dependency graph of the reactive statements of a component (defined by [[ref:sec-orderreactivestatements]]) contains a cycle. A statement that reads a binding it also assigns does not by itself form a cycle.

## Static semantics: warnings {#sec-legacy-reactive-warnings}

- [[req:legacy.reactive.invalid-placement]] In legacy mode, the compiler MUST emit the warning `reactive_declaration_invalid_placement` for each statement labelled `$` anywhere in a legacy component that is not a reactive statement: one nested in a block or function of the instance script, one in the module script, or one in a template expression (for example in the body of an arrow function that is the value of an `on:` directive or of an event attribute). Such a statement is an ordinary labelled statement and runs once, when it is reached.
- [[req:legacy.reactive.module-dependency]] The compiler MUST emit the warning `reactive_declaration_module_script_dependency` for each reference, inside a reactive statement, to a binding of the module script that is reassigned somewhere in the component. A reference to a module-script binding that is never reassigned is not warned about. (Module-script bindings are not reactive, [[ref:legacy.state.module-script]].)

> NOTE: The reference implementation emits `reactive_declaration_invalid_placement` twice for a statement labelled `$` in a function inside a reactive statement, because it visits the content of a reactive statement twice, and not at all for one in the context pattern of an each block, which it does not analyze. These are defects ([[ref:sec-annex-f-block-pattern-unchecked]]); the tests `91-legacy/reactive-invalid-placement-in-reactive` and `91-legacy/reactive-invalid-placement-each-pattern` are expected failures.

## Static semantics: implicit declarations {#sec-legacy-reactive-implicit}

If the body of a reactive statement is an expression statement whose expression is an assignment expression (with any assignment operator, including a compound or logical one such as `+=` or `??=`), and its left-hand side is an identifier or a destructuring pattern, then each identifier of the left-hand side (the identifiers of the pattern, but not of member expressions in it) that

1. does not start with `$`, and
2. does not resolve to a binding of the instance script, of the module script or of an enclosing scope,

is **implicitly declared**: a `let` binding of that name is declared at the top level of the instance script. An implicitly declared binding is held in a source like legacy state ([[ref:sec-legacy-state-runtime]]), initialized to undefined. Snippet blocks of the template are not considered: `$: x = 1` declares `x` even if a snippet at the top level of the root fragment is named `x`, which is then an error ([[ref:scope.top-level-namespace]]).

- [[req:legacy.reactive.implicit-declaration]] An assignment `$: name = expression` (or `$: ({ a, b } = expression)`, `$: [a, b] = expression`) to identifiers that are not declared MUST declare them as reactive bindings of the instance script, usable in the template and in other statements. An assignment to an identifier that is already declared assigns that binding; an assignment to a member expression declares nothing. A compound assignment also declares: `$: x += 1;` with no declaration of `x` declares `x`, which is undefined when the statement first runs, so `x` becomes NaN.

> NOTE: On the client, the reference implementation reads the internal source of an implicitly declared binding instead of its value on the left of a compound assignment (`$: x += 1` renders `[object Object]1`); the server renders `NaN`. This is a defect of the reference implementation ([[ref:sec-annex-f-implicit-compound]]).

## Static semantics: dependencies and assignments {#sec-legacy-reactive-dependencies}

For a reactive statement *r*:

- The **dependencies** of *r* are a List of the bindings referenced anywhere in *r* (including inside nested functions) that resolve to a declared binding of the component (not globals), except references that are only the target of an `=` assignment: a reference is excluded when it is the left-hand side of an assignment expression with operator `=`, or when it is contained in that left-hand side through a chain of member expressions only (as the object or as the computed property of each member expression of the chain). For example, in `obj[key] = value` both `obj` and `key` are excluded; in `obj[f(key)] = value`, `key` is not excluded because its parent is a call. A binding occurs once in the List even if referenced several times; if any of its references is not excluded, it is a dependency. The dependencies are ordered by the first reference to each of them in *r*, in source order, whether that reference is excluded or not: in `$: { obj[x] = 1; console.log(y, x); }` the dependencies are `x` and then `y`.
- The **assignments** of *r* are the bindings that are the target of an assignment expression or an update expression anywhere in *r* (including inside nested functions): for an assignment, the identifiers of the left-hand side pattern (a member expression target contributes nothing); for an update expression, the identifier operand or the root identifier of a member expression operand.

Only dependencies that are reactive (legacy state, props, implicitly declared bindings, store subscriptions, imports, `$$props` and `$$restProps`) can cause a re-run.

- [[req:legacy.reactive.dependencies]] A reactive statement MUST run again when one of its reactive dependencies changes, and only then. References inside functions defined in the statement are dependencies; state read only inside a function that is defined elsewhere and called by the statement is not. A binding that is only the target of `=` assignments (directly, or reached from a member expression target through member expressions only, including as a computed key such as `key` in `obj[key] = v`) is not a dependency; the target of a compound assignment or update expression is.
- [[req:legacy.reactive.store]] A store subscription (`$store`) referenced by a reactive statement MUST be a dependency: the statement runs again when the store's value changes.
- [[req:legacy.reactive.props]] A prop referenced by a reactive statement MUST be a dependency: the statement runs again when the prop changes.
- [[req:legacy.reactive.dollar-props]] When a reactive statement references `$$props`, it MUST run again when the value of any prop that the parent passes changes. When it references `$$restProps`, it MUST run again when the value of any prop that `$$restProps` contains ([[ref:legacy.props.rest-props]]) changes. (Writes to the two objects are specified by [[ref:legacy.props.dollar-props-write]].)

### OrderReactiveStatements ( statements ) {#sec-orderreactivestatements}

*statements* is the List of the reactive statements of a component, in source order.

```algorithm
OrderReactiveStatements(statements)
1. Let edges be a new empty List of pairs of bindings.
2. For each r of statements, for each a of the assignments of r, for each d of the dependencies of r that is not an assignment of r, append (a, d) to edges.
3. If the graph whose edges are edges (each binding identified by its name) contains a cycle, throw a compile error with code reactive_declaration_cycle.
4. Let ordered be a new empty List.
5. Let Visit(r) be the following steps:
   a. If ordered contains r, return.
   b. For each d of the dependencies of r that is not an assignment of r, in order, for each statement s of statements (in source order) that has, among its assignments, a binding with the same name as d, perform Visit(s).
   c. Append r to ordered.
6. For each r of statements, in order, perform Visit(r).
7. Return ordered.
```

- [[req:legacy.reactive.topological]] Reactive statements MUST run in the order computed by OrderReactiveStatements: a statement that assigns a binding runs before the statements that depend on that binding, even if it comes later in the source. Otherwise a statement keeps its place after the statements that precede it in source order, unless it is a transitive prerequisite of one of them, in which case it runs before that statement. Two statements that are not ordered by a dependency therefore do not always keep their source order.
- [[req:legacy.reactive.dependency-order]] When a statement has several dependencies that are assigned by other statements, the statements that assign them MUST be placed in the order of those dependencies in the List of dependencies (step 5.b): with `$: { obj[x] = 1; console.log(y, x); }`, `$: y = 2;` and `$: x = 1;` in this order, the statement that assigns `x` runs first, then the one that assigns `y`, then the first statement.

> EXAMPLE: With `let x = 0;` followed by `$: console.log('A', x);`, `$: console.log('B');` and `$: { console.log('C'); x = 1; }`, the statements run in the order C, A, B: C is a prerequisite of A, so it is placed before A, and B, which depends on nothing, keeps its place after A.

> NOTE: The ordering uses only the dependencies and assignments that the compiler sees in the statement. An assignment made inside a function that the statement calls does not order the statement before the statements that read the assigned binding. Conversely, because bindings are matched by name, an assignment to a local binding of a function defined in a statement (`$: { const f = () => { let x; x = 5; }; }`) orders that statement before the statements that depend on a top-level binding named `x`.

## Runtime semantics: client {#sec-legacy-reactive-client}

When the instance script of a legacy component is evaluated, each reactive statement is skipped where it occurs. After the last statement of the instance script has been evaluated (and before the template is instantiated), the runtime performs the following for each reactive statement *r* in the order of OrderReactiveStatements:

1. Create a **reactive statement effect** for *r*: an effect of kind `render` ([[ref:sec-createeffect]]) whose function reads every reactive dependency of *r* (Get of its source; for props, `$$props` and `$$restProps`, then ReadNestedState of the value, [[ref:sec-readnestedstate]]) and then, unless *r* has already run in the current flush, evaluates the body of *r* with Untrack ([[ref:sec-untrack]]).
2. Run it immediately, so the statements run once, in order, at initialization.

After these effects, the runtime creates one more effect of kind `render` that, when any reactive statement effect of the component is dirty, runs the dirty ones in the order of OrderReactiveStatements and then marks every statement as not having run in this flush. Writes made by a reactive statement do not reschedule the reactive statement effects or the template effects of the same component; they are seen because those effects run later in the same flush.

- [[req:legacy.reactive.initial-run]] Every reactive statement MUST run once during initialization, after all other statements of the instance script have run and before the template is evaluated, in the order of OrderReactiveStatements. A statement with no reactive dependencies runs only this once.
- [[req:legacy.reactive.rerun]] When a dependency of a reactive statement changes, the statement MUST run again in the next flush.
- [[req:legacy.reactive.timing]] Reactive statements MUST run in the flush, before the template of their component is updated: they do not run synchronously when a dependency is assigned, and the DOM of the component still shows the old values while they run.
- [[req:legacy.reactive.once-per-flush]] A reactive statement MUST run at most once per run of the reactive statement effects of its component, however many of its dependencies changed: changes made before a flush cause one run. When an effect that runs later in the same flush (for example a reactive statement of a child that writes a prop bound with `bind:`) changes a dependency again, the statement MUST run again in that flush.
- [[req:legacy.reactive.self-invalidation]] A reactive statement that assigns one of its own dependencies MUST NOT run again in the same flush because of that assignment; the new value is used by the template and by later statements.
- [[req:legacy.reactive.statement-kinds]] The body of a reactive statement MAY be any statement, including a block and an `if` statement; it is executed as written.
- [[req:legacy.reactive.break]] A `break $;` statement in the body of a reactive statement (outside nested functions and loops) MUST end the current run of the statement, on the client and on the server.
- [[req:legacy.reactive.writes]] A reactive statement MAY assign any binding, including legacy state read by the template; this is not a `state_unsafe_mutation` error ([[ref:sec-checkmutation]]).

## Runtime semantics: server {#sec-legacy-reactive-server}

- [[req:legacy.reactive.server]] During server rendering, each reactive statement MUST run exactly once, after the other statements of the instance script and before the template is rendered, in the order of OrderReactiveStatements.
