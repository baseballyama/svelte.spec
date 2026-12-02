---
id: sec-annex-g
title: "Annex G (informative): Quality of the conformance suite"
---

This annex measures how well the conformance suite ([[ref:sec-requirement-markers-tests]]) checks the behavior that this document specifies, by mutation testing of the reference implementation. It adds no requirement. That every requirement is listed by a test (checked by `pnpm coverage`) says that each requirement is exercised; it does not say that the tests would notice an implementation that gets the requirement wrong. Mutation testing estimates that: it makes many small changes to the reference implementation, one at a time, and counts the changes that make at least one test fail.

The results below are for svelte 5.59.2 and a snapshot of the suite of 5683 tests. They are a sample: the numbers change as tests are added, and a later run with the same seed gives other numbers if the suite has changed.

## Method {#sec-annex-g-method}

The tooling is in `tools/mutation` (`pnpm test:mutation`, options in the header of `tools/mutation/run.js`).

A **mutant** is the reference package with one change in one module under `src/`, made at the level of the syntax tree by one of the following operators:

| Operator | Change |
|---|---|
| ConditionalNegation | the condition of an `if`, a loop or a conditional expression is negated |
| ConditionalTrue, ConditionalFalse | the condition is replaced by `true` (not for loops) or `false` |
| ConditionalBoundary | `<` and `<=`, `>` and `>=` are exchanged |
| EqualityOperator | `===` and `!==`, `==` and `!=` are exchanged |
| ArithmeticOperator | `+` and `-`, `*` and `/` are exchanged, `%` becomes `*` |
| LogicalOperator | `&&` and `\|\|` are exchanged, `??` becomes `&&` |
| BitwiseOperator | `&` and `\|`, `<<` and `>>` are exchanged, `^` becomes `&` |
| AssignmentOperator | the compound assignment operators are exchanged the same way |
| UnaryOperator | `!`, `~`, unary `-` or `+` is removed |
| UpdateOperator | `++` and `--` are exchanged |
| BooleanLiteral | `true` and `false` are exchanged |
| ConstantReplacement | an integer literal `0` becomes `1`, `1` becomes `0`, any other `n` becomes `n + 1` |
| StringLiteral | a string literal becomes empty, an empty one non-empty |
| ArrayDeclaration | an array literal becomes `[]` |
| RemoveCall, RemoveAssignment | an expression statement that is a call, `new`, `await`, assignment or update is removed |
| RemoveThrow | a `throw` statement is removed |
| ReturnValue | the value of a `return` statement becomes `undefined` |
| RemoveEarlyExit | an `if` statement without `else` whose branch ends with `return` or `continue` is removed |
| SwapBranches | the branches of an `if`/`else` or of a conditional expression are exchanged |
| OptionalChaining | `?.` becomes `.` |
| MethodExpression | a call of `some`/`every`, `startsWith`/`endsWith`, `indexOf`/`lastIndexOf`, `min`/`max`, `push`/`unshift` and similar pairs calls the other method |

Mutants that are not valid modules are discarded. Mutants are not made where they could only change what this document leaves implementation-defined, as far as that can be told from the source: in the generated message modules (`errors.js`, `warnings.js`), whose text is implementation-defined and whose codes `pnpm check:diagnostics` checks, and in the arguments of calls of those modules (`e.code(node, ...)`, `w.code(node, ...)`), which only feed the message and the reported location.

Each mutant is written into a copy of the package in a scratch directory, next to a copy of `tests/`; the adapter `tests/adapters/mutant.js` is the reference adapter, and in that directory `svelte` resolves to the mutant. The tests run in the workers of the harness (`tests/harness/worker.js`). A test **counts** if it passes against the unchanged reference twice in a row; tests that fail against the reference (its expected failures) or that do not give the same result twice are left out. A mutant is

- **killed** if a test that counts fails against it, and run alone, still fails against the mutant and passes against the reference (a failure that only happens after other tests in the same worker is not counted, and the run goes on);
- **timeout** if such a test does not finish within its time limit, or crashes its worker, again also when run alone (the limit is 10 times the duration of the test against the reference, at least 10 seconds, and no more than the limit of the harness);
- **survived** if every test that executes the mutated code passes;
- **no coverage** if no test executes the mutated code.

A mutant runs only against the tests that execute the mutated code. The tooling finds them with one run of the suite against a copy of the package in which every statement, every function entry and every expression body of an arrow function or class field records that it ran; a mutant runs against the tests that ran its innermost enclosing statement. Code that runs when a module is evaluated (top-level declarations, and functions called by them) is not attributed to tests; its mutants run against every test that executes code of the same module or of a module that imports it. Killed and timeout mutants are **detected**; the **kill rate** is the share of detected mutants. The **kill rate of covered code** leaves out the mutants with no coverage.

An **equivalent** mutant cannot be detected by any test: the change does not alter the observable behavior of any program ([[ref:sec-observable-behavior]]), or alters only what this document leaves implementation-defined (Annex E). A surviving mutant that is not equivalent shows a **gap**: a behavior that a conforming program can observe, and that no test checks. Equivalence cannot be decided by machine; a sample of the surviving mutants was reviewed by hand ([[ref:sec-annex-g-triage]]).

## Results {#sec-annex-g-results}

The run used seed 1 and a sample of 1600 mutants from the eight areas below, out of 44458 mutants that the operators produce there. The sample of an area is proportional to the square root of its number of mutants, so that small areas get enough mutants to give a rate, and the total is weighted by the number of mutants of each area. Of the 5683 tests of the snapshot, 5563 counted (the others are expected failures of the reference or failed in one of the two runs). The run took 10.8 hours of worker time (about 1.5 hours with eight mutants in parallel); a mutant ran against a median of 41 tests.

| Area | Mutants (all) | Sampled | Killed | Timeout | Survived | No coverage | Kill rate | Kill rate of covered code | Adjusted kill rate |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `src/internal/client` | 13165 | 464 | 315 | 10 | 105 | 34 | 70.0% | 75.6% | 85.1% |
| `src/internal/server` | 1184 | 139 | 98 | 0 | 30 | 11 | 70.5% | 76.6% | 76.1% |
| `src/compiler/phases` | 28633 | 685 | 468 | 7 | 187 | 23 | 69.3% | 71.8% | 77.0% |
| `src/reactivity` | 659 | 104 | 71 | 2 | 27 | 4 | 70.2% | 73.0% | 82.5% |
| `src/store` | 193 | 56 | 55 | 0 | 1 | 0 | 98.2% | 98.2% | 98.2% |
| `src/motion` | 470 | 88 | 74 | 0 | 12 | 2 | 84.1% | 86.0% | 86.9% |
| `src/attachments` | 18 | 17 | 17 | 0 | 0 | 0 | 100% | 100% | 100% |
| `src/legacy` | 136 | 47 | 34 | 0 | 13 | 0 | 72.3% | 72.3% | 72.3% |
| **All (sample)** | 44458 | 1600 | 1132 | 19 | 375 | 74 | 71.9% | 75.4% | 81.2% |

The kill rate of the sample, weighted by the number of mutants of each area, is 69.9%. The **adjusted kill rate** leaves out the share of the surviving mutants that the triage found equivalent (61 of 150, applied to the survivors of each area). It estimates the share of mutants that change observable behavior and that the suite detects: about four in five. Most of the undetected rest are in the compiler (which has the most code per test), in the timing of asynchronous work, and in tables of data (character references, implicit ARIA roles).

By operator, removed and swapped conditions and changed return values are detected most often (ConditionalNegation 82.8%, ReturnValue 85.2%, UnaryOperator 87.5%); changed constants (ConstantReplacement 41.9%), swapped methods (45.5%) and bitwise operators (36.4%) least often. Changed constants are mostly entries of data tables, and bitwise operators mostly operate on the internal flags of the reactivity machine, where a mutant often changes only the work done, not its result. `tools/mutation/report.json` has the figures per operator.

The run also found two tests that fail against the unchanged reference when they run after other tests in the same worker, ordered by duration: `05-derived-effects/derived-dynamic-dependencies` (in the group of synchronous tests in production mode) and `08-async/abort-signal-fork-block-condition` together with `08-async/abort-signal-fork` (in the group of `experimental.async` tests). They pass alone and in the order of the harness. A test that depends on what earlier tests did to the runtime can hide or fake a failure of another implementation; these are listed so that they can be made independent.

## Triage of surviving mutants {#sec-annex-g-triage}

The triage sample is the 150 surviving mutants (status survived or no coverage) whose hash of the seed and the id is smallest (`node tools/mutation/show.js --sample 150 --seed 1`). Each was decided by reading the mutated code of the reference implementation and the tests that execute it; except where stated, a verdict was not confirmed by writing a test. A verdict marked **low confidence** depends on an analysis of the reference implementation that was not carried far enough to be sure, typically in the scheduling of batches. The decisions, with the requirement and the facet of each gap, are in `tools/mutation/triage.json`.

| Area | Triaged | Equivalent | Gaps | Gaps of low confidence | Gaps unreachable in the harness |
|---|---:|---:|---:|---:|---:|
| `src/internal/client` | 49 | 29 | 20 | 9 | 3 |
| `src/internal/server` | 12 | 3 | 9 | 5 | 1 |
| `src/compiler/phases` | 68 | 22 | 46 | 12 | 1 |
| `src/reactivity` | 12 | 6 | 6 | 2 | 0 |
| `src/store` | 1 | 0 | 1 | 1 | 0 |
| `src/motion` | 5 | 1 | 4 | 1 | 0 |
| `src/legacy` | 3 | 0 | 3 | 2 | 0 |
| **All** | 150 | 61 | 89 | 32 | 5 |

The 61 equivalent mutants fall into four groups:

- 29 change only what this document leaves implementation-defined: the output of `$inspect.trace` and its styling, the development labels of internal sources, the text of messages, the extra development output of `effect_update_depth_exceeded`, development metadata on elements, generated code and CSS text, and environment detection that cannot happen on the platform of the harness.
- 21 are redundant in the reference implementation: a guard that cannot fail where it is, a value that is written but never read, an optimization whose slow path gives the same result.
- 8 are in an internal debugging helper (`src/internal/client/dev/debug.js`) that nothing calls.
- 3 are in features outside this document: loose parsing for editor tooling and hot module replacement.

Of the 89 gaps, 80 name the requirement whose facet is not tested; 9 are behavior that no requirement covers. The requirements with more than one gap are `text.charref.named` and `text.charref.named-without-semicolon` (13 together: one entry each of the table of character references), `a11y.redundant-role` (5, entries of the table of implicit roles), `html.customizable-select.selectedcontent` (4, all unreachable in the harness), `async.batch.independent` (4), and with two each `props.ownership.binding`, `css.keyframes.scoped`, `css.analysis.sibling`, `store.sub.assign`, `state.dev.assignment-value-stale`, `async.abort.rerun`, `html.placement.ssr-dev`, `svelte-boundary.server.failed`, `legacy.api.create-class-component`, `lib.motion.tween.interpolate-option` and `lib.reactivity.url.component`.

The gaps suggest these additions to the suite, in order of the number of gaps they would close:

- data tables: a test that decodes every named character reference (the table of HTML is normative for `text.charref.named`), and one per entry of the implicit roles and autocomplete tokens used by the accessibility warnings;
- server rendering: the value of a store assignment, `$effect.pre` after an `await` of the script, failed boundaries in asynchronous rendering, the development-mode nesting check against ancestors other than the parent, and context in nested asynchronous steps;
- the reactive classes: `SvelteURL` (`origin`, `host` and the port), `MediaQuery` with `not`, and `spring`/`tweened` stores set again after they settled;
- several overlapping batches where effects depend on the changed state through deriveds, or are paused, and the abort signals of the runs they supersede;
- smaller facets: a falsy `autofocus`, a redispatched event at the element of the handler, the MathML namespace URI in `svelte:options`, single-quoted attribute selectors, a `selectedcontent` style, `$derived.by` in a constructor, and a style before a TypeScript script.

## Surviving mutants {#sec-annex-g-survivors}

All 449 surviving mutants of the sample (375 survived, 74 with no coverage) are listed in `tools/mutation/report.json` (`survivors`), each with its location in the reference package, the change, the number of tests that execute it and, for the 150 triaged ones, the verdict. The gaps of the triage sample are:

| Location | Operator | Requirement | Facet not tested |
|---|---|---|---|
| `src/compiler/phases/1-parse/index.js:96:10` | ConditionalFalse | [[ref:ts.lang]] | a component whose first `lang` attribute is not on a `script` element (for example `<style lang="scss">` before `<script lang="ts">`) |
| `src/compiler/phases/1-parse/read/options.js:110:8` | LogicalOperator | [[ref:options.ce.props]] | a `props` definition whose property is computed, or whose value is not an object literal |
| `src/compiler/phases/1-parse/read/options.js:179:6` | RemoveAssignment | [[ref:options.element.namespace-uri]] | `namespace="http://www.w3.org/1998/Math/MathML"` in `svelte:options` |
| `src/compiler/phases/1-parse/utils/entities.js:506:15` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&varkappa;`) |
| `src/compiler/phases/1-parse/utils/entities.js:736:13` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&bigvee;`) |
| `src/compiler/phases/1-parse/utils/entities.js:992:13` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&square;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1093:12` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&Kappa;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1142:10` | ConstantReplacement | [[ref:text.charref.named-without-semicolon]] | the code point of each legacy named character reference (here `&atilde`) |
| `src/compiler/phases/1-parse/utils/entities.js:1194:12` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&bumpe;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1333:12` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&minus;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1368:12` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&nsube;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1628:9` | ConstantReplacement | [[ref:text.charref.named-without-semicolon]] | the code point of each legacy named character reference (here `&acute`) |
| `src/compiler/phases/1-parse/utils/entities.js:1826:11` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&qopf;`) |
| `src/compiler/phases/1-parse/utils/entities.js:1858:11` | ConstantReplacement | [[ref:text.charref.named]] | the code point of each named character reference (here `&smte;`) |
| `src/compiler/phases/1-parse/utils/entities.js:2169:7` | ConstantReplacement | [[ref:text.charref.named-without-semicolon]] | the code point of each legacy named character reference (here `&ETH`) |
| `src/compiler/phases/1-parse/utils/html.js:129:6` | ConditionalNegation | [[ref:text.charref.named]] | a numeric character reference to a code point of the supplementary special-purpose plane |
| `src/compiler/phases/2-analyze/css/css-analyze.js:53:7` | ConditionalTrue | [[ref:css.keyframes.scoped]] | an at-rule other than `@keyframes` whose prelude is also used as an animation name (low confidence) |
| `src/compiler/phases/2-analyze/css/css-prune.js:829:52` | StringLiteral | [[ref:css.analysis.attribute]] | an attribute selector with a single-quoted value (`[type='text']`) |
| `src/compiler/phases/2-analyze/css/css-prune.js:948:5` | LogicalOperator | [[ref:css.analysis.type]] | a selector that matches content of an `option` through a `selectedcontent` element |
| `src/compiler/phases/2-analyze/css/css-prune.js:1024:10` | ConditionalNegation | [[ref:css.analysis.sibling]] | `+` combinator where the previous sibling definitely exists: siblings before it must not be considered |
| `src/compiler/phases/2-analyze/css/css-prune.js:1076:26` | EqualityOperator | [[ref:css.analysis.sibling]] | a `+` combinator across a snippet rendered at one site whose last element definitely exists (low confidence) |
| `src/compiler/phases/2-analyze/css/css-prune.js:1123:4` | RemoveEarlyExit | [[ref:css.analysis.snippet]] | a snippet that renders itself recursively, with a style that the pruning must analyze |
| `src/compiler/phases/2-analyze/css/utils.js:64:5` | LogicalOperator | [[ref:css.analysis.class-object-array]] | a `class` object with a spread or computed key, next to a style with a class selector |
| `src/compiler/phases/2-analyze/visitors/AwaitExpression.js:133:9` | ConditionalNegation | none | an `await` in the key of a computed property in a template expression (low confidence) |
| `src/compiler/phases/2-analyze/visitors/AwaitExpression.js:149:12` | BooleanLiteral | [[ref:async.script.sequential]] | an `await` in the initializer of a variable declaration of the instance script and what it blocks (low confidence) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:110:10` | StringLiteral | [[ref:a11y.redundant-role]] | `<dfn role="term">` (implicit role of `dfn`) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:111:2` | ArrayDeclaration | [[ref:a11y.redundant-role]] | `<dialog role="dialog">` (implicit role of `dialog`) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:134:2` | ArrayDeclaration | [[ref:a11y.redundant-role]] | `<output role="status">` (implicit role of `output`) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:138:3` | StringLiteral | [[ref:a11y.redundant-role]] | `<table role="table">` (the implicit role of `table`) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:140:15` | StringLiteral | [[ref:a11y.redundant-role]] | `<textarea role="textbox">` (implicit role of `textarea`) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:203:2` | StringLiteral | [[ref:a11y.autocomplete]] | `autocomplete="one-time-code"` must not be reported |
| `src/compiler/phases/3-transform/client/utils.js:75:29` | LogicalOperator | [[ref:legacy.immutable.props]] | a prop of an immutable legacy component that is mutated but never reassigned (low confidence) |
| `src/compiler/phases/3-transform/client/visitors/AssignmentExpression.js:60:55` | StringLiteral | [[ref:derived.class-field]] | a derived field declared by a constructor assignment with `$derived.by` |
| `src/compiler/phases/3-transform/client/visitors/AssignmentExpression.js:223:5` | LogicalOperator | [[ref:props.ownership.binding]] | assignments in a function binding or in a component prop arrow, in development mode (low confidence) |
| `src/compiler/phases/3-transform/client/visitors/AssignmentExpression.js:225:22` | StringLiteral | [[ref:props.ownership.binding]] | an assignment in a function binding (`bind:value={get, set}`) in development mode (low confidence) |
| `src/compiler/phases/3-transform/client/visitors/AssignmentExpression.js:228:7` | EqualityOperator | [[ref:props.ownership.binding]] | assignments in a function binding passed to a component, in development mode (low confidence) |
| `src/compiler/phases/3-transform/client/visitors/BreakStatement.js:17:6` | ConditionalTrue | none | a `break` statement inside a loop of a legacy component script (it must not end a reactive statement) (low confidence) |
| `src/compiler/phases/3-transform/css/index.js:87:11` | EqualityOperator | [[ref:css.keyframes.scoped]] | the name of a scoped `@keyframes` rule is rewritten together with the `animation` declarations that use it |
| `src/compiler/phases/3-transform/css/index.js:355:39` | EqualityOperator | [[ref:css.global.root]] | pseudo-classes other than `:root` and `:host` at the start of a selector (the scope requirement is placed before them) and `:root`/`:host` (no scope requirement) |
| `src/compiler/phases/3-transform/server/visitors/AssignmentExpression.js:78:3` | RemoveEarlyExit | [[ref:store.sub.assign]] | server rendering of an assignment to `$name` where `name` is not declared in the component (low confidence) |
| `src/compiler/phases/3-transform/server/visitors/CallExpression.js:18:12` | StringLiteral | [[ref:async.ssr.script]] | `$effect.pre` after a top-level `await` of the instance script, in server rendering (it must do nothing) |
| `src/compiler/phases/3-transform/server/visitors/DeclarationTag.js:83:15` | EqualityOperator | none | the server output of a declaration tag with several assignments, or with one, in async rendering (low confidence) |
| `src/compiler/phases/3-transform/server/visitors/VariableDeclaration.js:57:13` | StringLiteral | none | server rendering of a legacy-compatible `$props()` destructuring in a component that also uses `$$slots` |
| `src/compiler/phases/3-transform/server/visitors/VariableDeclaration.js:139:18` | MethodExpression | none | server rendering of a rune declaration with several declarators, where a later one reads an earlier one |
| `src/compiler/phases/nodes.js:216:9` | ConditionalNegation | [[ref:html.customizable-select.selectedcontent]] | an `optgroup` with content other than `option` elements (rich content of a customizable select) (unreachable in the harness) |
| `src/compiler/phases/scope.js:73:26` | ArrayDeclaration | none | a template expression that calls `String.fromCodePoint` with constant arguments (low confidence) |
| `src/internal/client/dev/assign.js:34:7` | ConditionalTrue | [[ref:state.dev.assignment-value-stale]] | an assignment with `??=` whose target holds a falsy value other than null or undefined, in development mode |
| `src/internal/client/dev/assign.js:56:6` | ConditionalNegation | [[ref:state.dev.assignment-value-stale]] | operator `&&=` with an `await` in the right-hand side |
| `src/internal/client/dom/blocks/boundary.js:430:12` | MethodExpression | [[ref:async.pending.effects-deferred]] | the order in which several effects deferred while a boundary was pending run when it resolves |
| `src/internal/client/dom/elements/attributes.js:431:6` | RemoveAssignment | [[ref:event.spread.handler]] | a non-delegated spread event handler that is removed and later added again (low confidence) |
| `src/internal/client/dom/elements/customizable-select.js:37:7` | ConditionalNegation | [[ref:html.customizable-select.selectedcontent]] | a `selectedcontent` element outside a `select` (unreachable in the harness) |
| `src/internal/client/dom/elements/customizable-select.js:54:82` | BooleanLiteral | [[ref:html.customizable-select.selectedcontent]] | the clone of the selected option is deep (`cloneNode(true)`) when the selection changes (unreachable in the harness) |
| `src/internal/client/dom/elements/customizable-select.js:92:5` | RemoveCall | [[ref:html.customizable-select.selectedcontent]] | hydration of the rich content of an `option` (unreachable in the harness) |
| `src/internal/client/dom/elements/events.js:301:6` | ConditionalFalse | [[ref:event.delegate.stop]] | a delegated handler that stopped propagation is not run again by a second listener at the same root (low confidence) |
| `src/internal/client/dom/elements/events.js:363:24` | ConstantReplacement | [[ref:event.delegate.redispatch]] | the same event object dispatched again at the element that has the delegated handler (the target itself) |
| `src/internal/client/dom/elements/misc.js:12:6` | ConditionalTrue | [[ref:attr.runtime.autofocus]] | an `autofocus` attribute whose value is falsy (the element must not be focused) |
| `src/internal/client/dom/operations.js:612:43` | StringLiteral | none | `defaultChecked` of an `input` rendered by a custom renderer |
| `src/internal/client/dom/template.js:326:7` | ConditionalFalse | none | removing or moving a block whose content ends with a `script` element that the client re-created so that it runs |
| `src/internal/client/reactivity/batch.js:767:5` | RemoveEarlyExit | [[ref:async.batch.independent]] | effects that depend on a committed source through a derived are re-validated in a batch that is still pending (low confidence) |
| `src/internal/client/reactivity/batch.js:778:16` | BitwiseOperator | [[ref:async.batch.independent]] | effects that are paused by an outro (inert) or eager effects are not re-validated when another batch commits (low confidence) |
| `src/internal/client/reactivity/batch.js:992:8` | ConditionalTrue | [[ref:async.batch.overlap]] | the value that teardowns and other batches see for a source that a later batch also wrote (low confidence) |
| `src/internal/client/reactivity/batch.js:1786:20` | BitwiseOperator | [[ref:async.batch.independent]] | re-runs of eager block effects skip branches destroyed or paused by an earlier re-run (low confidence) |
| `src/internal/client/reactivity/batch.js:1802:10` | ConditionalTrue | [[ref:async.batch.independent]] | writes made by an eager block re-run that are older than the captured version (low confidence) |
| `src/internal/client/runtime.js:340:6` | ConditionalFalse | [[ref:state.unsafe-mutation.local]] | a reaction that writes a source it created during the same run, outside async mode, is not invalidated by that write |
| `src/internal/client/runtime.js:400:4` | ConditionalFalse | [[ref:async.abort.rerun]] | the abort signal of a run that another batch still records is not aborted when this batch re-runs the reaction (low confidence) |
| `src/internal/client/runtime.js:432:19` | LogicalOperator | [[ref:async.abort.rerun]] | the abort signal of a derived that re-runs outside a batch view, or while it is not outdated (low confidence) |
| `src/internal/server/crypto.js:38:15` | StringLiteral | [[ref:api.hydratable.csp.hash]] | the hash computed where `Buffer` is not available (unreachable in the harness) |
| `src/internal/server/dev.js:76:14` | MethodExpression | [[ref:html.placement.ssr-dev]] | the nesting check against ancestors further up than the parent, where the order of ancestors matters (low confidence) |
| `src/internal/server/dev.js:82:8` | ConditionalTrue | [[ref:html.placement.ssr-dev]] | no warning for a valid nesting of an element inside a non-parent ancestor in development-mode server rendering |
| `src/internal/server/index.js:198:8` | ConditionalNegation | none | spreading an object with accessor properties into component props in server rendering: the getter is kept, not read at spread time |
| `src/internal/server/index.js:280:9` | ReturnValue | [[ref:store.sub.assign]] | the value of `$name = v` used as an expression in server rendering |
| `src/internal/server/renderer.js:262:6` | RemoveCall | [[ref:context.get]] | `getContext` after an `await` of a sibling async step in server rendering: the context must be restored (low confidence) |
| `src/internal/server/renderer.js:302:25` | BooleanLiteral | [[ref:context.set]] | `setContext` in a component rendered inside a child renderer of server rendering (the flag that makes it throw `set_context_after_init` defaults to set) (low confidence) |
| `src/internal/server/renderer.js:814:7` | RemoveAssignment | [[ref:svelte-boundary.server.failed]] | the `failed` snippet of a boundary rendered into the head after an error in async server rendering (low confidence) |
| `src/internal/server/renderer.js:817:7` | RemoveCall | [[ref:svelte-boundary.server.failed]] | the server output of a boundary whose `failed` snippet renders after an error in async rendering, then hydrated (low confidence) |
| `src/legacy/legacy-client.js:104:6` | RemoveEarlyExit | [[ref:legacy.api.create-class-component]] | binding checks of a component created with `createClassComponent` (the props object must report the internal legacy marker) (low confidence) |
| `src/legacy/legacy-client.js:104:10` | ConditionalNegation | [[ref:legacy.api.create-class-component]] | binding checks of a component created with `createClassComponent` (the props object must report the internal legacy marker) (low confidence) |
| `src/legacy/legacy-client.js:232:5` | OptionalChaining | [[ref:legacy.api.handlers]] | `handlers()` with a null or undefined function among its arguments |
| `src/motion/spring.js:82:31` | ConstantReplacement | [[ref:lib.motion.spring.momentum]] | the initial mass recovery rate of a `spring` store before the first `set` with `hard` or `soft` (low confidence) |
| `src/motion/spring.js:130:9` | ConditionalFalse | [[ref:lib.motion.spring.settle]] | setting a new target after a `spring` store has settled starts a new animation |
| `src/motion/tweened.js:38:4` | RemoveThrow | [[ref:lib.motion.tween.interpolate-option]] | the default interpolator throws when the start or target object is null |
| `src/motion/tweened.js:136:5` | RemoveAssignment | [[ref:lib.motion.tween.interpolate-option]] | the interpolator is created once when the movement starts, not again in later frames |
| `src/reactivity/map.js:272:9` | UnaryOperator | [[ref:lib.reactivity.map.keys]] | reading the entries after the map was changed outside a reaction, while an earlier reader still depends on the source of an existing key (low confidence) |
| `src/reactivity/media-query.js:17:84` | StringLiteral | [[ref:lib.reactivity.mediaquery.normalize]] | a query made only of keywords that contains `not` (it must not be wrapped in parentheses) |
| `src/reactivity/url.js:96:3` | RemoveCall | [[ref:lib.reactivity.url.component]] | assigning `host` re-runs the reactions that read `hostname` |
| `src/reactivity/url.js:202:3` | RemoveCall | [[ref:lib.reactivity.url.composite]] | a reaction that read `origin` re-runs when only the port changes |
| `src/reactivity/url.js:203:10` | ReturnValue | [[ref:lib.reactivity.url.component]] | the value of `origin` |
| `src/reactivity/window/index.js:102:10` | ReturnValue | [[ref:lib.window.scroll]] | the pending animation frame is cancelled when the last reader of `scrollX`/`scrollY` goes away (low confidence) |
| `src/store/utils.js:18:7` | ConditionalFalse | [[ref:store.sub.nullish]] | a store subscription that changes to a nullish store invalidates the subscribers (legacy `$:` statements that read it) (low confidence) |

The locations are in the reference package `svelte` 5.59.2 (line and column, 1-based).

## Limitations {#sec-annex-g-limitations}

- The sample is 1600 of the 44458 mutants that the operators produce in these areas; the kill rate of an area with few sampled mutants has a wide margin of error.
- The operators change one expression or statement. Faults that need several coordinated changes, and behavior that no single expression decides, are not modeled.
- Equivalence was decided for a sample of the survivors only. The adjusted kill rates assume that the other survivors are equivalent in the same proportion.
- The DOM of the harness is jsdom. Code paths of the reference implementation that depend on features jsdom does not have (layout, `ResizeObserver`, customizable select elements, real animation timing) cannot be reached by any test of this suite; their survivors are marked as such and are gaps of the harness rather than of the tests.
- Coverage is attributed to tests at the granularity of statements, so a mutant runs against tests that execute its statement even when they do not evaluate the mutated sub-expression; this costs time, not precision. Code that runs at module evaluation is attributed by module, which can leave out a test that depends on such code only through a third module; a mutant could then be reported as surviving although some test would detect it.
