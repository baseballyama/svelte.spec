---
id: sec-annex-g
title: "Annex G (informative): Quality of the conformance suite"
---

This annex measures how well the conformance suite ([[ref:sec-requirement-markers-tests]]) checks the behavior that this document specifies, by mutation testing of the reference implementation. It adds no requirement. That every requirement is listed by a test (checked by `pnpm coverage`) says that each requirement is exercised; it does not say that the tests would notice an implementation that gets the requirement wrong. Mutation testing estimates that: it makes many small changes to the reference implementation, one at a time, and counts the changes that make at least one test fail.

The results below are for svelte 5.59.2 and a snapshot of the suite of 6697 tests, taken after the first run of the sample (on a snapshot of 5683 tests) and used to run again every mutant that the earlier runs did not detect ([[ref:sec-annex-g-recheck]]). They are a sample: the numbers change as tests are added, and a later run with the same seed gives other numbers if the suite has changed.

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

The run used seed 1 and a sample of 1600 mutants from the eight areas below, out of 44458 mutants that the operators produce there. The sample of an area is proportional to the square root of its number of mutants, so that small areas get enough mutants to give a rate, and the total is weighted by the number of mutants of each area. Of the 6697 tests of the snapshot, 6557 counted (the others are expected failures of the reference or failed in one of the two runs). The first run took 10.8 hours of worker time (about 1.5 hours with eight mutants in parallel), the first recheck 3.2 hours (about 40 minutes with five in parallel), the second 4.4 hours (about 50 minutes with six in parallel, with the baseline and the coverage); a mutant ran against a median of 37 tests.

| Area | Mutants (all) | Sampled | Killed | Timeout | Survived | No coverage | Kill rate | Kill rate of covered code | Adjusted kill rate |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `src/internal/client` | 13165 | 464 | 317 | 10 | 105 | 32 | 70.5% | 75.7% | 85.3% |
| `src/internal/server` | 1184 | 139 | 99 | 0 | 29 | 11 | 71.2% | 77.3% | 76.7% |
| `src/compiler/phases` | 28633 | 685 | 480 | 7 | 183 | 15 | 71.1% | 72.7% | 79.4% |
| `src/reactivity` | 659 | 104 | 71 | 2 | 27 | 4 | 70.2% | 73.0% | 82.5% |
| `src/store` | 193 | 56 | 55 | 0 | 1 | 0 | 98.2% | 98.2% | 98.2% |
| `src/motion` | 470 | 88 | 75 | 0 | 13 | 0 | 85.2% | 85.2% | 92.0% |
| `src/attachments` | 18 | 17 | 17 | 0 | 0 | 0 | 100% | 100% | 100% |
| `src/legacy` | 136 | 47 | 36 | 0 | 11 | 0 | 76.6% | 76.6% | 76.6% |
| **All (sample)** | 44458 | 1600 | 1150 | 19 | 369 | 62 | 73.1% | 76.0% | 82.9% |

The kill rate of the sample, weighted by the number of mutants of each area, is 71.2%. The **adjusted kill rate** leaves out the share of the surviving mutants that the triage found equivalent (66 of 150, applied to the survivors of each area). It estimates the share of mutants that change observable behavior and that the suite detects: about five in six. Most of the undetected rest are in the compiler (which has the most code per test), in the timing of asynchronous work, and in tables of data (character references, implicit ARIA roles).

By operator, removed and swapped conditions and changed return values are detected most often (ConditionalNegation 84.4%, ReturnValue 85.2%, UnaryOperator 87.5%); changed constants (ConstantReplacement 41.9%), swapped methods (48.5%) and bitwise operators (36.4%) least often. Changed constants are mostly entries of data tables, and bitwise operators mostly operate on the internal flags of the reactivity machine, where a mutant often changes only the work done, not its result. `tools/mutation/report.json` has the figures per operator.

The tests of a worker share one instance of the runtime. A test that leaves work of the runtime unfinished, such as a batch that is never committed or discarded, changes what later tests in the same worker observe. The tooling runs the tests against a mutant ordered by duration, which the harness does not do, and it does not count a failure that does not repeat when the test runs alone; such a test is recorded as order-dependent for that mutant (`orderDependent` in the results, totals in `tools/mutation/report.json`). In the results (the mutants detected by the earlier runs and all mutants of the second recheck) this is recorded for 147 mutants, nearly all for three tests that also fail against the unchanged reference after particular earlier tests (they pass alone):

- `08-async/abort-signal-fork` (95 mutants) fails after `08-async/fork-timing-pending-changes`, which creates a fork and neither commits nor discards it; the pending fork changes which abort signals a later fork aborts.
- `05-derived-effects/derived-dynamic-dependencies` (117 mutants) evaluates its derived once more than expected while the runtime keeps a batch that it never processes. Such a batch is left by `19-custom-elements/prop-set-sync-during-parent-flush` and `parent-flush-each-after-host-accessor` (a batch made while the parent flush continues after the `flushSync` of the host accessor), by `05-derived-effects/effect-in-teardown` and by `07-reactivity/flushsync-in-traversal-write-not-dropped`, among others.
- `08-async/abort-signal-fork-block-condition` (36 mutants, all in the first run) is no longer in the suite.

The other 16 tests were recorded for one mutant each. When each worker group of the snapshot runs in full against the reference, ordered by duration, only `abort-signal-fork` and `derived-dynamic-dependencies` fail, so the state that those 16 saw was left by the mutant. A test that depends on what earlier tests did to the runtime can hide or fake a failure of another implementation; these tests are listed so that they, or the tests before them, can be made independent.

### Recheck after the suite grew {#sec-annex-g-recheck}

After the first run, 915 tests were added to the suite. The recheck (`--refresh --recheck`) took a new snapshot, computed the baseline and the coverage again, and ran again the 301 undetected mutants that more tests execute than before; detected mutants were not run again. 16 of the 301 were killed; the totals above include them (the first run alone gave a kill rate of 71.9%, 69.9% weighted, and 1132 killed, 375 survived, 74 with no coverage).

Seven of the 16 were in the triage sample, which checks the triage: the six that were judged gaps (`css-prune.js` at lines 948, 1024 and 1123, `css/utils.js:64`, `legacy-client.js:232` and `tweened.js:136`) were killed by tests written for those facets, and one that was judged equivalent was killed too, so that verdict was wrong: `src/compiler/phases/3-transform/css/index.js:255:9` (ConditionalNegation) comments out unused selectors of a minified (injected) style sheet instead of removing them, and since minified output does not write the opening `/*`, a used selector next to an unused one in a selector list stops matching (`17-styling/injected-unused-selectors`). The verdict had assumed that only the CSS text changes. The triage sample was then refilled with the next seven survivors by hash, which were all judged equivalent.

The first recheck only ran again the mutants that more tests executed than before, so a mutant whose covering tests had changed without growing, or whose tests had been edited, kept its old result. The rule now compares a fingerprint of the covering tests (their ids and the contents of their directories, and those of the harness and the adapters) that each result records, and runs a mutant again when it differs; results without a fingerprint run again. The second recheck took another snapshot of 6697 tests and ran all 433 undetected mutants again. Two were killed: `src/compiler/phases/3-transform/client/transform-client.js:727:9` (MethodExpression), a verdict of the triage that was wrong (below), by a test written for it, and `src/compiler/phases/2-analyze/css/utils.js:30:3` (RemoveCall), which was not in the triage sample, by `17-styling/analysis-class-and-unknown`. The other 431 are undetected again.

The equivalent verdict for `transform-client.js:727:9` was wrong. The mutant moves the `customElements.define` call that the `hmr` option guards to the start of the module body. The verdict had assumed that this changes nothing because the component function is hoisted, but the call runs `extend`, which can read `const` declarations of the module script; these are then not initialized yet, so evaluating the module throws a `ReferenceError` ([[ref:ce.compile.define-hmr]]). The test `19-custom-elements/compile-define-hmr-extend-module` passes against the reference and fails against the mutant. The triage sample was refilled with the next survivor by hash, a gap.

The runs that wrote the results are listed in `history` of `tools/mutation/report.json`. The first two entries were written afterwards, from the files of those runs (`backfilled`), because the tooling did not record a history then.


## Triage of surviving mutants {#sec-annex-g-triage}

The triage sample is the 150 surviving mutants (status survived or no coverage) whose hash of the seed and the id is smallest (`node tools/mutation/show.js --sample 150 --seed 1`). Each was decided by reading the mutated code of the reference implementation and the tests that execute it; except where stated, a verdict was not confirmed by writing a test. A verdict marked **low confidence** depends on an analysis of the reference implementation that was not carried far enough to be sure, typically in the scheduling of batches. The decisions, with the requirement and the facet of each gap, are in `tools/mutation/triage.json`, which keeps the eight verdicts of mutants that the rechecks killed ([[ref:sec-annex-g-recheck]]).

| Area | Triaged | Equivalent | Gaps | Gaps of low confidence | Gaps unreachable in the harness |
|---|---:|---:|---:|---:|---:|
| `src/internal/client` | 51 | 30 | 21 | 9 | 3 |
| `src/internal/server` | 12 | 3 | 9 | 5 | 1 |
| `src/compiler/phases` | 66 | 24 | 42 | 12 | 1 |
| `src/reactivity` | 12 | 6 | 6 | 2 | 1 |
| `src/store` | 1 | 0 | 1 | 1 | 0 |
| `src/motion` | 6 | 3 | 3 | 1 | 0 |
| `src/legacy` | 2 | 0 | 2 | 2 | 0 |
| **All** | 150 | 66 | 84 | 32 | 6 |

The 66 equivalent mutants fall into four groups:

- 30 change only what this document leaves implementation-defined: the output of `$inspect.trace` and its styling, the development labels of internal sources, the text of messages, the extra development output of `effect_update_depth_exceeded`, development metadata on elements, generated code and CSS text, and environment detection that cannot happen on the platform of the harness.
- 25 are redundant in the reference implementation: a guard that cannot fail where it is, a value that is written but never read, an optimization whose slow path gives the same result, a transformation that another visitor also makes.
- 8 are in an internal debugging helper (`src/internal/client/dev/debug.js`) that nothing calls.
- 3 are in features outside this document: loose parsing for editor tooling and hot module replacement of a component.

Of the 84 gaps, 75 name the requirement whose facet is not tested; 9 are behavior that no requirement covers. The requirements with more than one gap are `text.charref.named` and `text.charref.named-without-semicolon` (13 together: one entry each of the table of character references), `a11y.redundant-role` (5, entries of the table of implicit roles), `html.customizable-select.selectedcontent` (4, all unreachable in the harness), `async.batch.independent` (4), `props.ownership.binding` (3), and with two each `css.keyframes.scoped`, `store.sub.assign`, `state.dev.assignment-value-stale`, `async.abort.rerun`, `html.placement.ssr-dev`, `svelte-boundary.server.failed`, `legacy.api.create-class-component` and `lib.reactivity.url.component`.

The gaps suggest these additions to the suite, in order of the number of gaps they would close:

- data tables: a test that decodes every named character reference (the table of HTML is normative for `text.charref.named`), and one per entry of the implicit roles and autocomplete tokens used by the accessibility warnings;
- server rendering: the value of a store assignment, `$effect.pre` after an `await` of the script, failed boundaries in asynchronous rendering, the development-mode nesting check against ancestors other than the parent, and context in nested asynchronous steps;
- the reactive classes: `SvelteURL` (`origin`, `host` and the port), `MediaQuery` with `not`, and a `spring` store set again after it settled;
- several overlapping batches where effects depend on the changed state through deriveds, or are paused, and the abort signals of the runs they supersede;
- smaller facets: a falsy `autofocus`, a redispatched event at the element of the handler, the MathML namespace URI in `svelte:options`, single-quoted attribute selectors, `$derived.by` in a constructor, and a style before a TypeScript script.

## Surviving mutants {#sec-annex-g-survivors}

All 431 surviving mutants of the sample (369 survived, 62 with no coverage) are listed in `tools/mutation/report.json` (`survivors`), each with its location in the reference package, the change, the number of tests that execute it and, for the 150 triaged ones, the verdict. The gaps of the triage sample are:

| Location | Operator | Requirement | Facet not tested |
|---|---|---|---|
| `src/compiler/phases/1-parse/index.js:96:10` | ConditionalFalse | [[ref:source.ts.lang-attribute]] | a component in which an HTML comment comes before the TypeScript script (the mutant changes behavior only then; a `style` element with a `lang` attribute never matches the expression it guards). The triage named a requirement that does not exist and a facet that does not reach the mutant (since tested by `01-source/ts-after-html-comment`; the `style` case by `01-source/ts-style-lang-before-script`) |
| `src/compiler/phases/1-parse/read/options.js:110:8` | LogicalOperator | [[ref:options.ce.props]] | a `props` definition whose property is computed, or whose value is not an object literal (since tested by the `01-source/options-ce-props-*` tests) |
| `src/compiler/phases/1-parse/read/options.js:179:6` | RemoveAssignment | [[ref:options.element.namespace-uri]] | `namespace="http://www.w3.org/1998/Math/MathML"` in `svelte:options` (since tested by `01-source/options-namespace-mathml-uri-runtime`, which kills this mutant) |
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
| `src/compiler/phases/2-analyze/css/css-prune.js:1076:26` | EqualityOperator | [[ref:css.analysis.sibling]] | a `+` combinator across a snippet rendered at one site whose last element definitely exists (low confidence) |
| `src/compiler/phases/2-analyze/visitors/AwaitExpression.js:133:9` | ConditionalNegation | none | an `await` in the key of a computed property in a template expression (low confidence) |
| `src/compiler/phases/2-analyze/visitors/AwaitExpression.js:149:12` | BooleanLiteral | [[ref:async.script.sequential]] | an `await` in the initializer of a variable declaration of the instance script and what it blocks (low confidence) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:110:10` | StringLiteral | [[ref:a11y.redundant-role]] | `<dfn role="term">` (implicit role of `dfn`) (since tested by `92-diagnostics/table-implicit-roles-elements`, which kills this mutant in a copy of the reference changed by hand) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:111:2` | ArrayDeclaration | [[ref:a11y.redundant-role]] | `<dialog role="dialog">` (implicit role of `dialog`) (since tested by `92-diagnostics/table-implicit-roles-elements`, which kills this mutant in a copy of the reference changed by hand) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:134:2` | ArrayDeclaration | [[ref:a11y.redundant-role]] | `<output role="status">` (implicit role of `output`) (since tested by `92-diagnostics/table-implicit-roles-elements`, which kills this mutant in a copy of the reference changed by hand) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:138:3` | StringLiteral | [[ref:a11y.redundant-role]] | `<table role="table">` (the implicit role of `table`) (since tested by `92-diagnostics/table-implicit-roles-elements`, which kills this mutant in a copy of the reference changed by hand) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:140:15` | StringLiteral | [[ref:a11y.redundant-role]] | `<textarea role="textbox">` (implicit role of `textarea`) (since tested by `92-diagnostics/table-implicit-roles-elements`, which kills this mutant in a copy of the reference changed by hand) |
| `src/compiler/phases/2-analyze/visitors/shared/a11y/constants.js:203:2` | StringLiteral | [[ref:a11y.autocomplete]] | `autocomplete="one-time-code"` must not be reported (since tested by `92-diagnostics/table-autocomplete-valid`, which kills this mutant in a copy of the reference changed by hand) |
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
| `src/compiler/phases/3-transform/server/visitors/DeclarationTag.js:83:15` | EqualityOperator | none | the server output of a declaration tag with several assignments, or with one, in async rendering (low confidence) (since tested by `10-template-tags/decl-await-multiple-declarators`, which kills this mutant in server and hydrate mode in a copy of the reference changed by hand) |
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
| `src/internal/client/dom/operations.js:612:43` | StringLiteral | none | `defaultChecked` of an `input` rendered by a custom renderer (since tested by `22-custom-renderers/attribute-default-names-as-written`, which kills this mutant) |
| `src/internal/client/dom/template.js:326:7` | ConditionalFalse | none | removing or moving a block whose content ends with a `script` element that the client re-created so that it runs |
| `src/internal/client/reactivity/batch.js:767:5` | RemoveEarlyExit | [[ref:async.batch.independent]] | effects that depend on a committed source through a derived are re-validated in a batch that is still pending (low confidence) |
| `src/internal/client/reactivity/batch.js:778:16` | BitwiseOperator | [[ref:async.batch.independent]] | effects that are paused by an outro (inert) or eager effects are not re-validated when another batch commits (low confidence) |
| `src/internal/client/reactivity/batch.js:992:8` | ConditionalTrue | [[ref:async.batch.overlap]] | the value that teardowns and other batches see for a source that a later batch also wrote (low confidence) |
| `src/internal/client/reactivity/batch.js:1786:20` | BitwiseOperator | [[ref:async.batch.independent]] | re-runs of eager block effects skip branches destroyed or paused by an earlier re-run (low confidence) |
| `src/internal/client/reactivity/batch.js:1802:10` | ConditionalTrue | [[ref:async.batch.independent]] | writes made by an eager block re-run that are older than the captured version (low confidence) |
| `src/internal/client/reactivity/props.js:227:7` | ConditionalFalse | [[ref:props.reassign.local]] | a `$bindable` prop that is not bound but comes from a spread of a state object (`<Child {...obj} />` with `obj = $state(...)`), assigned in the child: the child must read the assigned value (since tested by `06-props/props-reassign-local-bindable-spread-state`, which kills this mutant) |
| `src/internal/client/runtime.js:340:6` | ConditionalFalse | [[ref:state.unsafe-mutation.local]] | a reaction that writes a source it created during the same run, outside async mode, is not invalidated by that write (since tested by `07-reactivity/effect-owned-source-through-derived-no-rerun`, which kills this mutant in a copy of the reference changed by hand) |
| `src/internal/client/runtime.js:400:4` | ConditionalFalse | [[ref:async.abort.rerun]] | the abort signal of a run that another batch still records is not aborted when this batch re-runs the reaction (low confidence) |
| `src/internal/client/runtime.js:432:19` | LogicalOperator | [[ref:async.abort.rerun]] | the abort signal of a derived that re-runs outside a batch view, or while it is not outdated (low confidence) |
| `src/internal/server/crypto.js:38:15` | StringLiteral | [[ref:api.hydratable.csp.hash]] | the hash computed where `Buffer` is not available (unreachable in the harness) |
| `src/internal/server/dev.js:76:14` | MethodExpression | [[ref:html.placement.ssr-dev]] | the nesting check against ancestors further up than the parent, where the order of ancestors matters (low confidence) |
| `src/internal/server/dev.js:82:8` | ConditionalTrue | [[ref:html.placement.ssr-dev]] | no warning for a valid nesting of an element inside a non-parent ancestor in development-mode server rendering |
| `src/internal/server/index.js:198:8` | ConditionalNegation | none | spreading an object with accessor properties into component props in server rendering: the getter is kept, not read at spread time (since tested under [[ref:component.props.spread]] by `15-components/props-spread-getter-read-time`) |
| `src/internal/server/index.js:280:9` | ReturnValue | [[ref:store.sub.assign]] | the value of `$name = v` used as an expression in server rendering |
| `src/internal/server/renderer.js:262:6` | RemoveCall | [[ref:context.get]] | `getContext` after an `await` of a sibling async step in server rendering: the context must be restored (low confidence) (since tested by `15-components/context-outside-after-awaits-microtask`, which kills this mutant in a copy of the reference changed by hand) |
| `src/internal/server/renderer.js:302:25` | BooleanLiteral | [[ref:context.set]] | `setContext` in a component rendered inside a child renderer of server rendering (the flag that makes it throw `set_context_after_init` defaults to set) (low confidence) |
| `src/internal/server/renderer.js:814:7` | RemoveAssignment | [[ref:svelte-boundary.server.failed]] | the `failed` snippet of a boundary rendered into the head after an error in async server rendering (low confidence) |
| `src/internal/server/renderer.js:817:7` | RemoveCall | [[ref:svelte-boundary.server.failed]] | the server output of a boundary whose `failed` snippet renders after an error in async rendering, then hydrated (low confidence) |
| `src/legacy/legacy-client.js:104:6` | RemoveEarlyExit | [[ref:legacy.api.create-class-component]] | binding checks of a component created with `createClassComponent` (the props object must report the internal legacy marker) (low confidence) |
| `src/legacy/legacy-client.js:104:10` | ConditionalNegation | [[ref:legacy.api.create-class-component]] | binding checks of a component created with `createClassComponent` (the props object must report the internal legacy marker) (low confidence) |
| `src/motion/spring.js:82:31` | ConstantReplacement | [[ref:lib.motion.spring.momentum]] | the initial mass recovery rate of a `spring` store before the first `set` with `hard` or `soft` (low confidence) |
| `src/motion/spring.js:130:9` | ConditionalFalse | [[ref:lib.motion.spring.settle]] | setting a new target after a `spring` store has settled starts a new animation |
| `src/motion/tweened.js:38:4` | RemoveThrow | [[ref:lib.motion.tween.interpolate-option]] | the default interpolator throws when the start or target object is null |
| `src/reactivity/map.js:272:9` | UnaryOperator | [[ref:lib.reactivity.map.keys]] | reading the entries after the map was changed outside a reaction, while an earlier reader still depends on the source of an existing key (low confidence) (since tested by `20-stdlib-reactivity/map-read-all-keeps-key-sources`, which kills this mutant) |
| `src/reactivity/media-query.js:17:84` | StringLiteral | [[ref:lib.reactivity.mediaquery.normalize]] | a query made only of keywords that contains `not` (it must not be wrapped in parentheses) (since tested by `20-stdlib-reactivity/mediaquery-normalize`, which kills this mutant) |
| `src/reactivity/url.js:96:3` | RemoveCall | [[ref:lib.reactivity.url.component]] | assigning `host` re-runs the reactions that read `hostname` (since tested by `20-stdlib-reactivity/url-host-setter` and `url-href-setter`, which kill this mutant) |
| `src/reactivity/url.js:202:3` | RemoveCall | [[ref:lib.reactivity.url.composite]] | a reaction that read `origin` re-runs when only the port changes (tested by `20-stdlib-reactivity/url-origin`, but the mutant is equivalent on the platform of the harness: in Node, the `origin` getter of `URL.prototype` reads `host`, which a `SvelteURL` overrides with a getter that reads the port; the verdict holds only in browsers, so this is a gap unreachable in the harness) |
| `src/reactivity/url.js:203:10` | ReturnValue | [[ref:lib.reactivity.url.component]] | the value of `origin` (since tested by `20-stdlib-reactivity/url-origin`, which kills this mutant) |
| `src/reactivity/window/index.js:102:10` | ReturnValue | [[ref:lib.window.scroll]] | the pending animation frame of `screenTop` is cancelled when its last reader goes away; the triage named `scrollX`/`scrollY`, but the code at this location is that of `screenTop` (since tested by `20-stdlib-reactivity/window-screen-stop`, which kills this mutant and its twin for `screenLeft` at line 80) |
| `src/store/utils.js:18:7` | ConditionalFalse | [[ref:store.sub.nullish]] | a store subscription that changes to a nullish store invalidates the subscribers (legacy `$:` statements that read it) (low confidence) |


The locations are in the reference package `svelte` 5.59.2 (line and column, 1-based).

## Limitations {#sec-annex-g-limitations}

- The sample is 1600 of the 44458 mutants that the operators produce in these areas; the kill rate of an area with few sampled mutants has a wide margin of error.
- The operators change one expression or statement. Faults that need several coordinated changes, and behavior that no single expression decides, are not modeled.
- Equivalence was decided for a sample of the survivors only. The adjusted kill rates assume that the other survivors are equivalent in the same proportion.
- The rechecks ran again only the mutants that the earlier runs did not detect. A mutant killed in an earlier run counts as killed even if the test that killed it changed since; and the two verdicts of the triage that later tests refuted ([[ref:sec-annex-g-recheck]]) show that the verdicts not checked by a test can be wrong.
- The tests of a worker share the runtime, and some tests leave unfinished work in it ([[ref:sec-annex-g-results]]). A failure against a mutant that only happens after other tests is not counted, and a test whose result against a mutant depends on state left by an earlier test can also pass where it would fail alone; such a mutant would be reported as surviving.
- The DOM of the harness is jsdom. Code paths of the reference implementation that depend on features jsdom does not have (layout, `ResizeObserver`, customizable select elements, real animation timing) cannot be reached by any test of this suite; their survivors are marked as such and are gaps of the harness rather than of the tests.
- Coverage is attributed to tests at the granularity of statements, so a mutant runs against tests that execute its statement even when they do not evaluate the mutated sub-expression; this costs time, not precision. Code that runs at module evaluation is attributed by module, which can leave out a test that depends on such code only through a third module; a mutant could then be reported as surviving although some test would detect it.
