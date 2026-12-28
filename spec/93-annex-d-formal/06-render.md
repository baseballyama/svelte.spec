---
id: sec-annex-d-render
title: Lean model of client rendering
---

The library `SvelteRender` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models the runtime semantics of components on the client, as chapters 02 and 09 to 16 describe them: text and expression tags, elements with their attributes and directives, `#if`, `#each`, `#key` and `#await` blocks, snippets and render tags, `@const` and `@html` tags, components, `svelte:element`, `svelte:boundary`, `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head`, event attributes and the two-way bindings `bind:value` and `bind:checked`. It gives two semantics of a template and proves that they agree:

- a **denotational** semantics, `render`, that maps a fragment and a scope to a DOM forest: what InstantiateFragment ([[ref:sec-instantiatefragment]]) produces, as a pure function of the values in scope;
- an **operational** semantics, `mount` and `update`, that builds an instance (the block effects with the DOM nodes they own) and then runs the block and render effects of that instance again in a new scope, keeping, updating, creating and destroying DOM nodes as the algorithms of those chapters do, with keyed reconciliation of `#each` blocks.

It then connects the operational semantics to the reactivity model of [[ref:sec-annex-d-lean]] ([[ref:sec-annex-d-render-reactive]]): the template expressions are evaluated by the render and block effects of that model, and the main theorems, `dom_after_flush` and `dom_after_flush_current`, are that once a flush completes, the DOM built from the values that these effects computed at their last runs is the DOM that `render` gives for the current state, provided that the effects answer every expression that `render` evaluates. It rests on `update_view` (an update of an instance in which no `svelte:boundary` shows its `failed` snippet gives the DOM that `render` gives for the new scope) and on Theorem H' (`no_lost_updates`) of the reactivity model. Other theorems state which DOM nodes an update keeps and which ones it creates, how event handlers run along an event path ([[ref:sec-annex-d-render-events]]), and that transitions do not change the DOM once they have finished ([[ref:sec-annex-d-render-transitions]]). What these theorems establish, and what they do not, is stated in [[ref:sec-annex-d-render-theorems]] and [[ref:sec-annex-d-render-not-proved]]. An executable, `svelte-model render`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-render-files}

| File | Content |
|---|---|
| `SvelteRender/Basic.lean` | the core language `RNode`, programs `Prog`, scopes, `RCtx`, the abstract DOM `Tree`, instances `Inst`, `view`, `healthy`, `ownIds` |
| `SvelteRender/Attrs.lean` | attribute values, ClassTokenSet, the inline style, the scope of a fragment, each keys, snippet and prop scopes |
| `SvelteRender/Semantics.lean` | `render`, `mount`, `update`, `reuse` |
| `SvelteRender/WF.lean` | well-formed instances: `WF`, `WFs`, `WFItems` |
| `SvelteRender/Theorems.lean` | `mount_view` and the lemmas on `Except` |
| `SvelteRender/Restrict.lean` | `render` with a restricted evaluation: `Ext`, `render_restrict`, `render_restrict_ok` ([[ref:sec-annex-d-render-reactive]]) |
| `SvelteRender/UpdateProofs.lean` | `update_view` |
| `SvelteRender/Identity.lean` | what an update keeps: `uList_ownIds`, `each_keyed_reuse`, `if_same_branch_keeps`, `key_same_keeps` |
| `SvelteRender/WFProofs.lean` | `mount_wf`, `update_wf`, `update_after_mount` |
| `SvelteRender/Fresh.lean` | what an update creates: `mount_gen`, `update_gen`, `key_change_new`, `if_switch_new`, `each_keyed_new`, `dyn_change_new`, `html_same_keeps`, `html_change_new`; runs of the model: `Reach`, `reach_wf`, `reach_gen`, `reach_fresh`, `reach_view` |
| `SvelteRender/Blocks.lean` | unkeyed each blocks (`each_unkeyed_length`, `each_unkeyed_reuse`, `each_unkeyed_new`), await blocks (`await_same_state_keeps`, `await_switch_new`) and boundaries (`boundary_failed_stays`, `boundary_catch_new`, `boundary_failed_view`) |
| `SvelteRender/Events.lean` | special elements (`stripL`, `headL`, `targetData`, `targetDataI`), event paths and dispatch (`eventPathWith`, `eventPath`, `dispatch`) and their theorems ([[ref:sec-annex-d-render-events]]) |
| `SvelteRender/Transitions.lean` | transitions as an overlay of runs (`TRun`, `observe`) and their final states ([[ref:sec-annex-d-render-transitions]]) |
| `SvelteRender/MotionRun.lean` | the timing of one transition run on the fake clock: configurations, StartRun, RunProgress, reversal, keyframes ([[ref:sec-annex-d-render-motion]]) |
| `SvelteRender/MotionMachine.lean` | the machine of transitions in nested `#if` blocks: managers, runs, TransitionsOf, PauseTransitions, ResumeTransitions, MaybeScheduleIntro, animation frames ([[ref:sec-annex-d-render-motion]]) |
| `SvelteRender/MotionProofs.lean` | theorems about TransitionsOf, MaybeScheduleIntro, cancelled removals and finished runs, and lemmas on the end times of outros |
| `SvelteRender/MotionInvariants.lean` | theorems about the machine as a whole: the closure of PauseTransitions removes the branch at its last call, a cancelled removal stays cancelled through every later flush and frame, the intros that `instList` and `mount` schedule |
| `SvelteRender/MotionLib.lean` | AnimateEachUpdate, `flip`, the functions of `svelte/transition` and `crossfade`, with their FLIP and natural-state theorems |
| `SvelteRender/MotionFix.lean` | the fixing of the removed items of an animated each block over a layout that is a parameter (`fixAll`) |
| `SvelteRender/MotionNested.lean` | a unit that an update deselects keeps its content (`slot_nested`, `each_nested`) |
| `SvelteRender/MotionExamples.lean` | `#guard` checks of the machine: reversal, local and global intros and outros, `in:` and `out:`, delays, `flip` |
| `SvelteRender/MotionCommand.lean` | the subcommand `motion` ([[ref:sec-annex-d-render-motion-executable]]) |
| `SvelteRender/AxiomsMotion.lean` | the axiom audit of the theorems of `MotionRun.lean`, `MotionProofs.lean`, `MotionInvariants.lean`, `MotionLib.lean` and `MotionFix.lean`; those of `MotionNested.lean` are in `AxiomsMotionUnits.lean` |
| `SvelteRender/Reactive.lean` | read programs `Rd`, the wiring of expressions to effects, `effCtx`, `stateCtx`, `Realizes`, `dom_after_flush` and `dom_after_flush_current` ([[ref:sec-annex-d-render-reactive]]) |
| `SvelteRender/ReactiveExamples.lean` | instances of `dom_after_flush` and `dom_after_flush_current` whose hypotheses are proved, for an expression tag and for an `#if` block, and `#guard` checks of runs with a stale and a current DOM |
| `SvelteRender/Oracle.lean` | `ctxOf`: the `RCtx` of a runtime oracle `JsOracle` |
| `SvelteRender/Tiny.lean` | the tiny expression language and its oracle ([[ref:sec-annex-d-render-tiny]]) |
| `SvelteRender/Lower.lean` | lowering of `SvelteCore` syntax to the core language ([[ref:sec-annex-d-render-core]]) |
| `SvelteRender/Command.lean` | the subcommand `render` and the canonical DOM ([[ref:sec-annex-d-render-executable]]) |
| `SvelteRender/Examples.lean` | `#guard` checks of the tiny oracle, of `render` on a keyed each block, of the dispatch of clicks and of `svelte:head`, of the order of the listeners of special elements, of nullish handlers, of the bound properties, of several title elements, of prop fallbacks, of `svelte:element` and of HTML tags |
| `SvelteRender/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-tests.js` | the test generator ([[ref:sec-annex-d-render-tests]]) |
| `tests/suite/90-formal-render/` | the generated tests |
| `tools/gen-lean-render-motion-tests.js` | the test generator of transitions and of `svelte/transition` and `svelte/animate` ([[ref:sec-annex-d-render-motion-tests]]) |
| `tests/suite/90-formal-render-motion/` | its generated tests |
| `SvelteRender/ComponentsTree.lean` | the instance tree: scripts, context maps, InstantiateComponent, flushes, slots, destruction, `mount`, `unmount`, runs ([[ref:sec-annex-d-render-components]]) |
| `SvelteRender/ComponentsMaps.lean`, `SvelteRender/ComponentsScript.lean` | the laws of context maps and of one instance script |
| `SvelteRender/ComponentsLaws.lean` | context scoping, lifecycle ordering, slots and runs (`mount_read`, `mount_runs_order`, `unmount_spec`, `reach_shape`, `slot_switch`, ...) |
| `SvelteRender/ComponentsFuel.lean` | recursion without a bound: `render_mono`, `render_stable`, `render_unique` |
| `SvelteRender/ComponentsApi.lean` | `createContext`, calls outside a component, the target of `mount` and `unmount` |
| `SvelteRender/ComponentsMisc.lean` | `$bindable`, raw snippets, debug tags, declaration tags, boundaries, head order |
| `SvelteRender/ComponentsDom.lean` | the instances whose content is in the document (`instPaths_loc`, `instPaths_doc`, `reach_users_dom`) |
| `SvelteRender/ComponentsCommand.lean` | the subcommand `render-components` ([[ref:sec-annex-d-render-components-executable]]) |
| `SvelteRender/AxiomsComponents.lean` | the axiom audit of the theorems of `SvelteRender/Components*.lean` |
| `tools/gen-lean-components-tests.js` | the test generator of components ([[ref:sec-annex-d-render-components-tests]]) |
| `tests/suite/90-formal-render-components/` | its generated tests |
| `SvelteRender/Rows1112AllBind.lean` | checkbox and radio groups, `select` (single and multiple), content bindings, `bind:files`, `bind:muted`, `bind:paused` and `bind:currentTime` on the reactivity machine ([[ref:sec-annex-d-render-rows-1112-all-bind]]) |
| `SvelteRender/Rows1112AllLog.lean` | the whole log of the dispatch of a delegated event on every path, `rlog`, `full_log_skip`, `full_log`, `full_log_imm` ([[ref:sec-annex-d-render-rows-1112-all-log]]) |
| `SvelteRender/Rows1112AllForward.lean` | event handlers forwarded by spread rest props, and the element of a spread on the dispatch model ([[ref:sec-annex-d-render-rows-1112-all-forward]]) |
| `SvelteRender/AxiomsRows1112All.lean` | the axiom audit of these three files |
| `tools/gen-lean-render-rows-11-12-tests.js`, `tests/suite/90-formal-render-rows-11-12/` | their generator and generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. `SvelteRender` adds nothing to `SvelteCore`. It imports `SvelteReactivity` (in `SvelteRender/Reactive.lean` and the files that import it only) and changes nothing in it.

## Core language {#sec-annex-d-render-core}

The template of a component (`SvelteCore.Fragment`) is lowered to the core language `RNode`, which keeps what the client runtime needs and leaves JavaScript as opaque fragments (`SvelteCore.Js`). Lowering performs the static steps that the runtime algorithms assume:

| Source | Core language | Clauses |
|---|---|---|
| text and expression tags | a text run `text` of texts and expressions | [[ref:sec-cleanfragmentnodes]], [[ref:sec-expression-tag-runtime]] |
| `{@html e}` | `html e` | [[ref:sec-html-tag]] |
| regular element | `element ns tag attrs children`, with its namespace | [[ref:sec-elementnamespace]], [[ref:sec-childnamespace]] |
| `class`, `style`, other attributes, event attributes | `classAttr`, `styleAttr`, `attr`, `event` | [[ref:sec-attribute-runtime-client]], [[ref:sec-class-attribute]], [[ref:sec-event-attributes-syntax]] |
| `class:` and `style:` directives | `classDir`, `styleDir` | [[ref:sec-class-directive-runtime]], [[ref:sec-style-directive-runtime]] |
| `transition:`, `in:`, `out:`, `animate:`, `use:`, attachments | dropped; transitions are an overlay ([[ref:sec-annex-d-render-transitions]]) | |
| `bind:value={e}`, `bind:checked={e}` | the attribute `bind:value` or `bind:checked` with the value `e` (the bound property), after the checks of ValidateBindTarget for these names | [[ref:bind.value.property]], [[ref:bind.checked.initial]], [[ref:sec-validatebindtarget]] |
| `svelte:window`, `svelte:document`, `svelte:body` | a pseudo-element named after it, whose event attributes are its listeners | [[ref:svelte-window.event]], [[ref:svelte-document.event]], [[ref:svelte-body.event]] |
| `svelte:head` | a pseudo-element named `svelte:head` with its content as children | [[ref:svelte-head.client.insert]] |
| `#if`, `#each`, `#key`, `#await` | `ifb`, `each`, `key`, `await` (`:else if` as a nested `ifb`) | chapter 12 |
| `#snippet` | `snippet name sid`, the body in the snippet table of `Prog` | [[ref:sec-snippet-block-syntax]] |
| `{@render f(args)}`, `{@render f?.(args)}` | `render f args optional` | [[ref:sec-render-tag]] |
| `{@const p = e}` | `constTag p e` | [[ref:sec-const-tag]] |
| component element | `comp name props snippets` (snippet props and `children`) | [[ref:sec-components]] |
| `svelte:element` | `dynamic ns this attrs children`, with its static namespace | [[ref:sec-svelte-element]], [[ref:sec-svelteelementnamespace]] |
| `svelte:boundary` | `boundary failed children` | [[ref:sec-svelte-boundary]] |

The executable lowers with `SvelteRender/UnifyLower.lean` ([[ref:sec-annex-d-render-unify]]), which processes white space with CleanFragmentNodes ([[ref:sec-cleanfragmentnodes]]) and computes namespaces with the models of [[ref:sec-namespaces]], reads `<svelte:options>` and lowers render tags with a conditional callee; the table describes `SvelteRender/Lower.lean`, whose white space and namespaces are the approximations of [[ref:sec-annex-d-render-simplifications]]. The pseudo-elements of the special elements are placed after the `@const` tags and snippets of their fragment; they are not in place ([[ref:sec-cleanfragmentnodes]] step 1), and `stripL` removes them from the DOM of the fragment ([[ref:sec-annex-d-render-events]]). Lowering rejects `bind:value` on an element other than `input` and `textarea` and `bind:checked` on an element other than an `input` whose `type` attribute is the static text `checkbox` (`bind_invalid_target`, [[ref:bind.target.valid-elements]], [[ref:bind.target.checked-type]]; `svelte:element` counts as its own element name). Spread attributes, `bind:value` on `select` and on an `input` whose `type` is dynamic, `number` or `range`, bindings other than `bind:value` and `bind:checked` (and every binding of `svelte:window`, `svelte:document` and `svelte:body`), `on:` and `let:` (on elements and on components; the other directives are compile errors on components), an `xmlns` attribute of `svelte:element` whose value is an expression, the attributes of `svelte:boundary`, and `svelte:options` and the other special elements make lowering fail with an error, except that `svelte:options`, `svelte:fragment` and the legacy special elements are not rendered in place and are dropped. An attachment on a component is dropped: it is passed as a Symbol-keyed prop, which a component without rest props never reads.

## Abstract DOM and instances {#sec-annex-d-render-dom}

**DOM.** A `Tree V` is a text node, raw HTML (the string of an HTML tag), or an element with a namespace, a tag name, its element data `EData` and its children. `EData` holds the content attributes (name and String value), the class token set ([[ref:sec-classtokenset]]) or none, the inline style declarations (name, value, `!important`) or none, and the event listeners (name and value), which are not otherwise interpreted. Two DOMs are observably equivalent when their canonical forms are equal ([[ref:sec-annex-d-render-executable]]); `render` and `view` produce `Tree` values, and the theorems state equality of these values, which implies observable equivalence.

**Instances.** An `Inst V` is the tree of block effects of a mounted fragment, with the DOM nodes each one owns: `text id s` and `elem id ns tag d children` own a DOM node with identity `id`; `raw id v s` is the content of an HTML tag, inserted for the value `v`; `ifb taken c`, `each items fbOn fb` with `item key c`, `key k c`, `await branch c`, `call sid c` (a render tag), `comp c`, `dyn tag c` (`svelte:element`) and `boundary failed c` are the block effects of chapters 12 to 16 with the state they keep (the branch, the items with their keys, the key value, the settled branch, the error of a failed boundary). `Inst.view` is the DOM of an instance. A `NodeId` is a pair of the generation (the number of the `mount` or `update` call that created the node) and a path. A text node or an element keeps its identity exactly while the model keeps the effect that owns it; the nodes of an HTML tag keep theirs while the effect is kept and the value stays strictly equal ([[ref:html-tag.update]]). `Inst.ownIds` are the identities of the text nodes and elements that an instance owns directly (outside nested blocks, render tags, components, `svelte:element` and HTML tags), and `Inst.ids` the identities of all its nodes.

## JavaScript {#sec-annex-d-render-javascript}

JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). Rendering uses it only through the record `RCtx V` of abstract operations, which every definition and theorem takes as a parameter `C`: `eval` (evaluate a fragment in a template scope), `text` (the String of a value for a text node, empty for nullish), `truthy`, `nullish`, `string?`, `list` (EachCollectionToList, [[ref:sec-eachcollectiontolist]]), `bind` and `bindParams` (BindingInitialization of a context pattern or a snippet parameter list), `sameValueZero`, `strictEq` (IsStrictlyEqual), `isUndefined`, `classOf` (ToClassAttribute and ToClassValue, [[ref:sec-toclassattribute]], [[ref:sec-toclassvalue]]), `awaitState` (IsThenable, [[ref:sec-isthenable]], and the settlement of a thenable), `index`, `ofString`, `true_`, `undefined`, and the values thrown for a duplicate key and passed as `reset`. An evaluation either returns a value or ends with `Err.js v` (a thrown value, which boundaries catch) or `Err.model m` (a construct outside the model).

`ctxOf O E` (`SvelteRender/Oracle.lean`) builds an `RCtx` from any runtime oracle `O : JsOracle V H` of `SvelteCore` and an environment `E` (a heap and the settlement of thenables): free references of a fragment resolve to the bindings of the template scope ([[ref:sec-resolvebinding]]), and assignments, global references and host objects are model errors. The oracle is a parameter, never an axiom, so every theorem holds for every oracle and every environment.

### The tiny oracle {#sec-annex-d-render-tiny}

`SvelteRender/Tiny.lean` defines one concrete `JsOracle`: a small expression language with a tokenizer, a parser and an evaluator. It is used by the executable and the generated tests, not by the theorems. Its values are integers, strings, booleans, `null`, `undefined`, arrays and objects (without identity: two of them are never SameValue, so a `#key` block or a keyed `#each` block whose key is an array or an object recreates its content at every update, where the runtime keeps it while the same object is the key; the generator only uses keys that are integers, strings and booleans). Its expressions are literals, array and object literals, identifiers, member access, `.length`, the operators `+ - * % ! === !== < > <= >= && || ??`, conditional expressions, the call `Array.from`, and the call `H(label, stop)`, which the generated tests define as an event handler that logs `label` and stops propagation when `stop` is truthy, and which the oracle evaluates to an object with these two properties; its patterns are identifiers, array and object patterns and default values. For these values the evaluator follows ECMA-262 (ToBoolean, ToString of integers and arrays, strict equality, string concatenation, SameValueZero); everything else throws or is a model error.

## Semantics {#sec-annex-d-render-semantics}

All three functions are defined in `SvelteRender/Semantics.lean` by structural recursion on the core language, inside a recursion on a bound `fuel` for the bodies of components and snippets.

- `render P C fuel sc ns : R V (List (Tree V))` computes the scope of the fragment (`fragScope`: `@const` tags in order, then the snippets of the fragment, which close over that scope, [[ref:sec-template-declarations]]), and then the DOM of each node: the text of a text run; an element with its attributes (`attrsOf`: [[ref:sec-attribute-runtime-client]], with ClassTokenSet and the inline style of [[ref:sec-class-directive-runtime]] and [[ref:sec-style-directive-runtime]]) and children; the branch of an `#if` block that the test selects; the items of an `#each` block in the scope of each item (context, index), or its fallback when the list is empty, and the exception for a duplicate key ([[ref:sec-createeachblock]]); the body of a `#key` block; the pending, then or catch branch of an `#await` block by the state of the value ([[ref:sec-createawaitblock]]); the body of a snippet in the scope of its closure and parameters ([[ref:sec-render-tag]]); the body of a component in the scope of its props, where a prop whose attribute is absent or undefined takes its fallback value ([[ref:sec-components]], [[ref:props.fallback.undefined]]); an element whose tag is the value of `this`, or nothing for a falsy value, created in the namespace of ElementCreationNamespace ([[ref:sec-elementcreationnamespace]]) with its attributes applied as for an element with a spread attribute ([[ref:sec-createdynamicelement]], [[ref:sec-applyspreadattributes]]); and for a boundary, the content, or when it throws, the `failed` snippet with the error and `reset`, or the error itself without one ([[ref:sec-createboundary]]).
- `mount P C g fuel p sc ns : R V (List (Inst V))` builds the instance that the same steps create, with node identities of generation `g` and path `p`.
- `update P C g fuel p sc ns is : R V (List (Inst V))` runs the effects of the instance `is` again in the scope `sc`: text nodes and elements are kept, their text and data recomputed; the nodes of an HTML tag are kept when the new value is strictly equal to the old one and created again otherwise; an `#if` block keeps its branch while the test selects the same branch and creates the other one otherwise; an `#each` block builds the new list of items, each one reusing the content of the item with a SameValueZero key (keyed, [[ref:sec-createeachblock]]) or at the same position (unkeyed), and creating the others, with the fallback when the list is empty; a `#key` block keeps its content while the key is SameValueZero and creates it again otherwise; an `#await` block keeps its branch for a value in the same state; `svelte:element` keeps the element while the tag is the same; components and render tags update their content; a boundary that has not failed updates its content, and switches to the `failed` snippet when that throws, while a failed boundary stays failed and updates the `failed` snippet.

## Theorems {#sec-annex-d-render-theorems}

Every theorem is checked by the kernel and listed in `SvelteRender/Axioms.lean` (the theorems of `SvelteRender/Components*.lean` in `SvelteRender/AxiomsComponents.lean`, [[ref:sec-annex-d-render-components-theorems]]); none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. `lake env leanchecker --fresh SvelteRender` replays every declaration of the library and of its imports in the kernel. (`lake env leanchecker` without arguments checks only the root package `SvelteReactivity`; with Lean 4.36.0, `leanchecker` without `--fresh` on several modules at once often stops with a segmentation fault while it loads the imports, as described in [[ref:sec-annex-d-static]], and succeeds on each module alone.) The theorems hold for every program `P`, every `RCtx` `C`, and so for every JavaScript oracle.

**Mount is render.** The DOM of a mounted instance is the denotation of the fragment, and both fail with the same error otherwise:

```lean
theorem mount_view (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode),
    (mount P C g n p sc ns).map Inst.viewL = render P C n sc ns
```

`render` and `mount` compute an element's state, text runs, scopes and props with the same functions (`attrsOf`, `textRun`, `fragScope`, `itemScope`, `snippetScope`, `propScope`), so `mount_view` is a consistency check between two definitions of instantiation: it shows that the instance tree is built correctly, not that these functions follow the specification.

**Update is render.** For a well-formed instance with no failed boundary, the DOM after an update in a new scope is the denotation of the fragment in that scope, whatever the scope the instance was built in:

```lean
theorem update_view (g : Nat) : ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)), WFs P ns is → Inst.healthyL is = true →
    (update P C g n p sc ns is).map Inst.viewL = render P C n sc ns
```

The hypotheses are satisfiable (`mount_wf`, and the examples of `SvelteRender/Examples.lean`). What `update_view` establishes is that the reconciliation of the model (kept and recreated branches, keyed and unkeyed items, kept elements and text nodes) does not depend on the history of the instance: an update that re-evaluates every expression gives the same DOM as a mount from scratch. That the runtime's fine-grained updates, which re-run only the effects whose dependencies changed, reach that DOM is the subject of [[ref:sec-annex-d-render-reactive]], where each evaluation is answered by the output of an effect of the reactivity model. Like `mount_view`, it cannot detect a deviation from the specification in the functions that `render` and `update` share; the generated tests check those against the reference implementation.

`mount_wf` and `update_wf` show that `mount` and `update` produce well-formed instances. Together they give:

```lean
theorem update_after_mount (g₀ g₁ n : Nat) (p : List Nat) (sc₀ sc₁ : Scope V) (ns : List RNode)
    (is : List (Inst V)) (hm : mount P C g₀ n p sc₀ ns = .ok is) (hh : Inst.healthyL is = true) :
    (update P C g₁ n p sc₁ ns is).map Inst.viewL = render P C n sc₁ ns
```

For sequences of updates, `Reach P C n p ns g is` holds for the instances that a run reaches: a mount, then updates with increasing generations, as the executable performs them. `reach_wf` shows that they are well-formed, and `reach_view` that the next update of such an instance in any scope is `render` in that scope, provided no boundary of the instance has failed:

```lean
theorem reach_view {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) (hh : Inst.healthyL is = true) (g' : Nat) (sc : Scope V) :
    (update P C g' n p sc ns is).map Inst.viewL = render P C n sc ns
```

Nothing guarantees `healthy` along a run: a boundary that handles an exception stays failed ([[ref:sec-annex-d-render-not-proved]]).

**What an update keeps.** `uList_ownIds`: an update keeps the identity of every text node and element that a fragment owns directly. `each_keyed_reuse`, `if_same_branch_keeps` and `key_same_keeps` state that the item of a retained key, the branch that stays selected and the content of a `#key` block whose key is SameValueZero to the old one are updated in place: the new content is the result of `uList` on the old content, not of a new instantiation, so the statements about updates apply again to the blocks, components and HTML tags nested in it, and the nodes it owns directly keep their identities. For keyed each blocks:

```lean
theorem each_keyed_reuse (p : List Nat) (sc : Scope V) {coll key : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {ks : List V} {j : Nat} {k k0 : V} {c : List (Inst V)}
    (hw : WF P (.each coll ctx idx (some key) body fb) (.each items fbOn fbI))
    (h : uNode P C g callM callU p sc (.each coll ctx idx (some key) body fb)
      (.each items fbOn fbI) = .ok x')
    (hks : eachKeysOf C sc coll ctx idx (some key) = .ok ks) (hj : ks[j]? = some k)
    (hr : lookupKey C.sameValueZero k items = some (k0, c)) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item k0 c') ∧
      (∃ s, uList P C g callM callU (j :: 1 :: p) 0 s body c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c
```

Here `ks` are the keys of the new list, `k` the key at position `j`, and `c` the content of the old item with that key: the new item at position `j` keeps its old key value `k0`, its content is `c` updated in place, and the nodes that `c` owns directly keep their identities. `html_same_keeps`: the nodes of an HTML tag keep their identity when the new value is strictly equal to the old one.

**What an update creates.** `mount_gen`: every node that a mount of generation `g` creates has generation `g`. `update_gen`: every node after an update of generation `g` has generation `g` or is a node of the instance before the update. `key_change_new`, `if_switch_new`, `each_keyed_new`, `dyn_change_new` and `html_change_new`: the content that [[ref:key.change]], [[ref:if.update.switch]], [[ref:each.keyed.insert]], [[ref:svelte-element.tag-change]] and [[ref:html-tag.update]] recreate consists of nodes of the generation of the update. `reach_gen` and `reach_fresh`: along a run, such nodes are not nodes of the instance before the update, so they are new DOM nodes:

```lean
theorem reach_fresh {n : Nat} {p : List Nat} {ns : List RNode} {g g' : Nat}
    {is : List (Inst V)} (h : Reach P C n p ns g is) (hlt : g < g') :
    ∀ id : NodeId, id.1 = g' → id ∉ Inst.idsL is
```

**Unkeyed each blocks, await blocks and boundaries** (`SvelteRender/Blocks.lean`). `each_unkeyed_length`: after an update with a non-empty list, an unkeyed each block has exactly one item per element ([[ref:each.unkeyed.grow]], [[ref:each.unkeyed.shrink]]). `each_unkeyed_reuse`: the item at a position that the old instance had is the old item updated in place, with the nodes it owns directly kept ([[ref:each.unkeyed.positional]]):

```lean
theorem each_unkeyed_reuse (p : List Nat) (sc : Scope V) {coll : Js} {ctx : Option Js}
    {idx : Option String} {body fb : List RNode} {items fbI : List (Inst V)} {fbOn : Bool}
    {x' : Inst V} {xs : List V} {j : Nat} {k0 : V} {c : List (Inst V)}
    (hw : WF P (.each coll ctx idx none body fb) (.each items fbOn fbI))
    (h : uNode P C g callM callU p sc (.each coll ctx idx none body fb) (.each items fbOn fbI) = .ok x')
    (hxs : eachListOf C sc coll = .ok xs) (hj : j < xs.length)
    (hr : itemAt j items = some (k0, c)) :
    ∃ items' c', x' = .each items' false [] ∧ items'[j]? = some (.item k0 c') ∧
      (∃ s0 s, itemScope C sc ctx idx (xs[j]'hj) j = .ok s0 ∧ fragScope C s0 body = .ok s ∧
        uList P C g callM callU (j :: 1 :: p) 0 s body c = .ok c') ∧
      Inst.ownIdsL c' = Inst.ownIdsL c
```

The content of the item is updated in the scope of the body for the new element at position `j`. `each_unkeyed_new`: the item at a position from the old number of items on consists of new nodes. `await_same_state_keeps` and `await_switch_new`: an await block keeps its branch, updated in place with the fragment of that branch (`awaitBody`), while the state of its value (pending, a value for the then clause, a rejection) selects the branch it shows ([[ref:await.pending-kept]], [[ref:await.then-update]]), and shows the other branch with new nodes otherwise. `boundary_failed_stays`: a failed boundary stays failed ([[ref:svelte-boundary.reset]]); `boundary_failed_view`: after an update, it shows its `failed` snippet rendered with the exception it handled last, the old one or a new one thrown by the update of the snippet ([[ref:svelte-boundary.failed-effect-error]]); `boundary_catch_new`: a boundary whose content throws during an update shows its `failed` snippet with new nodes ([[ref:svelte-boundary.catch.update]], [[ref:svelte-boundary.remove-content]]). `boundary_failed_view` is stated for the bodies of components and snippets (`callU`, `callM`) that satisfy the hypotheses of `uList_view`, as in `SvelteRender/UpdateProofs.lean`.

The other theorems are lemmas: `mapM_except_length`, `mapM_except_getElem`, `indexed_length`, `itemAt_some`, `itemAt_none`, `each_update_items`.

### Reactivity {#sec-annex-d-render-reactive}

`SvelteRender/Reactive.lean` runs the template on the reactivity model of [[ref:sec-annex-d-lean]] (`SvelteReactivity`), whose states `St V` and graphs `Graph V` it imports unchanged.

- A read program `Rd V α` reads signals with Get ([[ref:sec-get]]), each continuation choosing the next read from the value read, and ends with a result. `Rd.toEff` is the effect function that runs it; it never writes a source (`noWrite_toEff`), as render and block effects only read state ([[ref:sec-reactivity-effect-kinds]]).
- A `Wiring` gives the effect that evaluates an expression in a scope (`site`) and the read program of each effect (`prog`). `Realizes G ev W` states that every such effect exists in the graph `G`, runs that program, and that the program computes `ev σ sc e` for every valuation `σ` of the signals. JavaScript stays the parameter `ev`; `Realizes` is a property of it (it reads state only through Get), not an axiom.
- `served st x`: effect `x` is live, was not dropped by a flush stopped by the round limit, is not a suspended effect that has not run since, and did not throw in its last run (its exception propagates, [[ref:sec-reactivity-errors]]): the effects that Theorem H' covers.
- `effCtx C W st` is the `RCtx` of the DOM in state `st`: an expression is answered by its effect with the result that the effect's read program computes from the values its last run read (the dependencies `st.effDeps x` with their recorded values, step 4 of [[ref:sec-get]]), whether that run was in the last flush or earlier. `stateCtx C ev W G st` answers the same expressions with `ev` on the current values of the signals (`trueVal`). In both, an expression without a served effect is a model error.

`effect_output_current` derives from `no_lost_updates` that after a completed flush, the output of a served effect is its output on the current values; `effCtx_after_flush` that `effCtx C W st' = stateCtx C ev W G st'`. With `update_view`, this gives:

```lean
theorem dom_after_flush (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (n : Nat) (hf : flush G n st = .ok st') (gen fuel : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (hw : WFs P ns is) (hh : Inst.healthyL is = true) :
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL =
      render P (stateCtx C ev W G st') fuel sc ns
```

For every reachable state of an acyclic graph that runs the algorithms of the specification and every flush of it that completes, the update of any well-formed instance with no failed boundary (built in any earlier state), with its expressions answered by the effects, gives what `render` gives with the expressions answered by the same effects on the current state. This equation alone does not say that the DOM is the render of the current state: for a wiring that leaves an expression that the fragment evaluates without a served effect (for example the wiring with no site), both sides are the same model error. The content of the theorem is therefore stated with the hypothesis that the render through the served effects succeeds:

```lean
theorem dom_after_flush_current (P : Prog) (C : RCtx V) {G : Graph V}
    {ev : (Sig → V) → Scope V → Js → R V V} {W : Wiring V} (hg : G.Acyclic)
    (hrm : G.Std) (hR : Realizes G ev W) {st st' : St V} (hr : Reachable G st)
    (n : Nat) (hf : flush G n st = .ok st') (gen fuel : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (hw : WFs P ns is) (hh : Inst.healthyL is = true)
    {ts : List (Tree V)} (hok : render P (stateCtx C ev W G st') fuel sc ns = .ok ts) :
    (update P (effCtx C W st') gen fuel p sc ns is).map Inst.viewL = .ok ts ∧
      render P (withEval C (ev (trueVal G st'.src))) fuel sc ns = .ok ts
```

When every expression that the render evaluates has a served effect (`hok`), the DOM after the update is `ts`, and `ts` is the render of the current state with every expression evaluated by `ev` on the current values of the signals. The second conjunct is `render_restrict_ok` (`SvelteRender/Restrict.lean`): when an evaluation `f₁` answers each expression as `f₂` does or with a model error (`Ext`, `stateCtx_ext`), `render` with `f₁` gives what `render` with `f₂` gives, or a model error (`render_restrict`), because no construct catches a model error (boundaries catch thrown values only). This replaces the assumption of complete dependency tracking of the earlier model: which effects re-ran in the flush does not matter, since every served effect holds the output it computes on the current values. `mount_after_flush` is `dom_after_flush` for `mount`. `event_then_flush`: an event handler that writes sources (`writes`), then a completed flush, gives the render of the state after the flush. `bind_roundtrip` concerns the binding expression `e` of a bound element, evaluated in the scope `sc` by the effect `x` (`W.site sc e = some x`), when `e` designates source `i` (its evaluation is the value of source `i` in every valuation, as for `bind:value={s}`): after the binding's Set of the element's value `v` ([[ref:bind.runtime.update]], with the default strict equality of sources), `e` evaluates to `v` (DOM to state); after the next completed flush, the served effect `x` answers `e` with the value of source `i` in the state after the flush, which the bound property is set to (state to DOM); and the DOM is as in `dom_after_flush`. That the flush leaves source `i` equal to `v` is not proved ([[ref:sec-annex-d-render-not-proved]]). `set_src_val` and `set_src_val_std` are the lemmas on Set, and `reachable_writes`, `served_parts`, `stateCtx_ext`, the lemmas on `Ext` and the theorems on `Rd` (`pre_toEff`, `reachesWrite_toEff`, `eval_congr`) are lemmas.

`SvelteRender/ReactiveExamples.lean` proves the hypotheses for two templates, each on a graph whose effects read the signals of its expressions (`acyclic`, `std`, `realizes`, and `flush_completes`, from Theorem D' of the reactivity model): `<p>{a}</p>` with one render effect, and `{#if a}<p>{b}</p>{/if}` with the block effect of the `#if` block and the render effect of `{b}`. It states the instances `example_dom_after_flush` and `example_block_dom_after_flush`, and checks with `#guard` that the hypothesis `hok` holds after the mount, that the DOM after a write and before the next flush is stale (`effCtx` gives the old value, `stateCtx` the new one) and is current after the flush, and that the update of the `#if` block mounted with a falsy test creates the branch with the current value of `b` after the writes and the flush, which is the render with every expression evaluated.

### Events and special elements {#sec-annex-d-render-events}

`SvelteRender/Events.lean`. `Tree.stripL` removes the pseudo-elements of the special elements from a DOM forest; `headL` is the content of the `svelte:head` elements in document order. `targetData t ts` gives the listeners of the special elements named `t` of a DOM forest in document order; `targetDataI t is` gives those of an instance in the order in which they were added, which is the order that [[ref:event.special.parent-first]] prescribes: the listeners of a component instance are added when it is initialized, which is when it creates its special element (lowering places it before the other nodes of the fragment, so before the components that it renders), so they are in the order of creation of the special elements (`idLe`: generation, then the path in the instance tree), and a component that a later update creates adds its listeners after those of the components that already exist. `targetDataI_perm`: these are the listeners of `targetData` of the DOM of the instance, reordered (with `specials_view`, the special elements of `Inst.view` are those of the instance). An event attribute whose handler is nullish adds no listener ([[ref:event.handler.nullish]]). `eventPathWith tgt ts path` is the event path of a bubbling event dispatched on the element at `path` of the DOM of the fragment (after `stripL`): that element and its ancestors, then `body`, `document` and `window`, whose element data `tgt` gives; `eventPath is path` uses the DOM of the instance `is` and `targetDataI`. `dispatch stops type path` gives the handlers that one dispatch runs ([[ref:sec-dispatchdelegated]]): all the handlers of a node for the event type, in order, then those of the next node outwards, unless a handler of the node stopped propagation; whether a handler stops propagation is the parameter `stops`. Theorems: `dispatch_prefix` (the handlers that run are a prefix of the handlers of the path in path order, [[ref:event.delegate.path-order]]), `dispatch_target_first`, `dispatch_all` (without stopPropagation every handler runs), `dispatch_append`, `dispatch_stop` (after a node one of whose handlers stops propagation nothing further out runs, while all the handlers of that node do, [[ref:event.delegate.stop]]), `dispatch_eventPath` (the handlers of `svelte:body`, `svelte:document` and `svelte:window` run after those of the elements, in that order, unless one of them stopped propagation, [[ref:event.special.after-delegated]]), `eventPath_update` (the elements of the event paths of the DOM after an update, with their listeners, are those of the rendered DOM), `targetDataI_perm`, and the lemmas `specialsL_append`, `specials_view` and `specialsL_view`. The special targets at the end of an event path are not a function of the rendered DOM, since the order of their listeners depends on when their components were created. Delegation itself (one listener at the root, [[ref:sec-delegated-handlers]]) is not modelled: `dispatch` is the order that delegation must reproduce.

### Transitions {#sec-annex-d-render-transitions}

Lowering drops `transition:`, `in:`, `out:` and `animate:`, so `render`, `mount` and `update` give the DOM once every transition has finished. `SvelteRender/Transitions.lean` describes the document while runs are in progress as an overlay on that DOM: a run `TRun` is an intro, which applies the declarations of its current keyframe to the inline style of its element, replacing the declarations of the same properties (`overlayStyle`, [[ref:transition.run.css]]), or an outro, which keeps the nodes of removed content at their place, given as the path of the parent element and the position among its children (`insertAt`, [[ref:transition.outro.wait]]), each with the time at which it finishes; `observe dom runs t` is the document at time `t`. `outro_wait` and `intro_running` state the document while a run is in progress; `observe_final`, `outro_final` and `intro_final` that once the runs have finished their nodes and styles are gone ([[ref:sec-transitionin]], [[ref:transition.run.fill]]); `no_transitions` that without runs the document is the DOM of the instance ([[ref:transition.outro.immediate]]); and

```lean
theorem transitions_final (P : Prog) (C : RCtx V) (g n : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is is' : List (Inst V)) (ts : List (Tree V)) (hw : WFs P ns is)
    (hh : Inst.healthyL is = true) (hu : update P C g n p sc ns is = .ok is')
    (hr : render P C n sc ns = .ok ts) (runs : List (TRun V)) (t : Nat)
    (hdone : ∀ r ∈ runs, r.dur ≤ t) : observe (Inst.viewL is') runs t = ts
```

that once every run has finished, the document is the render of the new scope. These theorems follow from the definition of the overlay, which applies a run exactly while it has not finished, and from `update_view`: they check that definition, not a property of the algorithms of [[ref:sec-intros-outros]]. The runs themselves (which ones an update starts, their nodes and keyframes, their timing, reversal, outro groups and animations) are not derived from the template or from the update: they are the parameter `runs`, which the theorems do not constrain. [[ref:sec-annex-d-render-motion]] derives them, for elements in nested `#if` blocks, from the template and the updates, with their timing on the fake clock. The generated tests of the transition family check [[ref:transition.outro.wait]] and the final DOM against the reference implementation independently of `observe` ([[ref:sec-annex-d-render-tests]]).

The other theorems are lemmas: the rules of `Except.map` (`E.*`), `viewL_append`, `viewL_eq_flatten`, `mapR_indexed_view`, `mapR_length`, `mapR_getElem`, `mapR_forall`, `indexed_getElem`, `lookupKey_wf`, `lookupKey_wfs`, `itemAt_wf`, `itemAt_wfs`, `reuse_wf`, `reuse_wfs`, `mapR_items_wf`, `mem_idsL`, `newIds_idsL`, `freshOr_idsL`, `freshOr_of_new`, `freshOr_mono`, `lookupKey_sub`, `itemAt_sub`, `reuse_sub`, and the mutual inductions `mList_view`, `mNode_view`, `uList_view`, `uNode_view`, `mList_wf`, `mNode_wf`, `uList_wf`, `uNode_wf`, `uNode_ownIds`, `mList_gen`, `mNode_gen`, `uList_gen`, `uNode_gen`.

### Not proved {#sec-annex-d-render-not-proved}

- **Effects of the template.** `dom_after_flush` and `dom_after_flush_current` take the wiring of expressions to effects (`Realizes`) as a hypothesis: the model does not compile a template to a reactivity graph, and does not prove that the effects that blocks create and destroy are the served effects of the evaluations the current branches make. In particular, that every expression that `render` evaluates has a served effect (the hypothesis `hok` of `dom_after_flush_current`) is not derived from the template; without it, `dom_after_flush` can hold because both sides are the same model error. `SvelteRender/ReactiveExamples.lean` shows that `hok` holds for its examples after the mount and after a write and a flush.
- **Flushes keep the sources.** That a flush of a graph of render effects leaves the sources unchanged is not proved; `bind_roundtrip` states the value of the binding expression after the binding's Set, and the value that the effect of the binding expression answers after the flush (the value of the bound source in the state that the flush ends in), not that this value is the element's value. The executable computes the state after a binding's Set ([[ref:sec-annex-d-render-executable]]), and the generated tests check the DOM that follows against the reference implementation.
- **The shared functions.** That `attrsOf`, `textRun`, `fragScope`, `itemScope`, `snippetScope` and `propScope` follow the clauses they cite is not proved; `render`, `mount` and `update` share them, so the theorems do not test them. The generated tests check them against the reference implementation.
- **Failed boundaries.** `update_view` and `reach_view` assume that no boundary of the instance has failed (`healthy`). A failed boundary keeps its `failed` snippet until `reset` is called ([[ref:sec-createboundary]]), which depends on the history of the instance, not on the current scope, so the DOM after the update is not a function of the scope. The generated tests check such updates against the executable instead.
- **Uniqueness of identities.** That two distinct nodes of one instance have distinct identities is not proved. That a created node is not a node of the instance before the update is proved for runs (`reach_fresh`); the tests check both against the reference runtime.
- **Lowering.** That the lowering agrees with the static steps of the specification is proved for white space (`cleanN_proj`, [[ref:sec-annex-d-render-unify-ws]]), not for namespaces and the classification of attributes.
- **The tiny oracle.** That the tiny oracle agrees with ECMA-262 on its subset is not proved; the generated tests sample it.
- **Server rendering and hydration** are not part of this model.
- **Dispatch.** That `dispatch` is what delegation computes ([[ref:sec-dispatchdelegated]]: one listener at the root, `currentTarget`, managed and native listeners, [[ref:event.delegate.after-native]]) is not proved here; [[ref:sec-annex-d-render-bindings-events-dispatch]] proves it for one delegation root and elements without native or managed listeners (`delegation_eq_dispatch`), and the generated tests compare it with the reference implementation. That the order of creation of the special elements (`idLe`) is the order in which the runtime adds their listeners is not proved either; the generated tests with special elements in child components created at different times compare it with the reference implementation.
- **Transitions.** Which runs an update starts, their nodes and when they finish are parameters of `observe`; that they are those of [[ref:sec-intros-outros]] is not proved for `observe`, and the transition theorems of [[ref:sec-annex-d-render-transitions]] follow from the definition of the overlay. The machine of [[ref:sec-annex-d-render-motion]] computes them for `#if` blocks; it is not connected to `update` ([[ref:sec-annex-d-render-motion-not-proved]]).

## The executable {#sec-annex-d-render-executable}

`svelte-model render` ([[ref:sec-annex-d-core-executable]]) reads one object, or an array of objects, with the fields `main` (the name of the root component), `components` (each with `name`, `props` with optional default expressions, and `fragment`, a `SvelteCore.Fragment`), `steps` and an optional `fuel` (default 64). A step is either the root scope (the names of the root scope and the expression texts of their values) or an event `{"event": {"bound": k, "value": v}}` or `{"event": {"bound": k, "checked": b}}`: an `input` event that sets the value, or a `change` event that sets the checked state, of the bound element number `k` of the main component in document order ([[ref:bind.value.input-event]], [[ref:bind.checked.change-event]]). For an event step the model does the binding's Set ([[ref:bind.runtime.update]]): the root scope of the step is the scope of the step before, with the state that the binding expression names (an identifier of the root scope) set to the String or the Boolean; a binding expression that is not such an identifier, and a bound element inside a block, a component or `svelte:element`, are outside the model. It evaluates expressions with the tiny oracle, mounts step 0 with generation 0, updates the instance for each later step with the next generation, and writes for each step `html` (the canonical DOM of the instance, without the special elements, `stripL`), `rendered` (the canonical DOM of `render` in the step's scope), `elements` (the identity of each element, in document order, as `generation:path`), `texts` (for each element of `elements`, the identity of its content when that is a single text run or a single HTML tag, otherwise null), `clicks` (for each element, the labels of the handlers that a bubbling `click` dispatched on it runs, `dispatch` along `eventPath`, with the listeners of the special elements in the order in which they were added), `head` (the canonical DOM of the content of `svelte:head`, title elements excluded), `title` (`document.title` as the title elements of `svelte:head` set it, or null when none has: after the mount, the title text of the title element instantiated last; after an update, the title text of the last title element, in the order of instantiation, that the update created or whose title text it changed, and otherwise the title before the update, [[ref:svelte-head.title.client]], [[ref:svelte-head.title.client-several]]) and, for an event step, `set` (the name of the state and the String of the value that the binding wrote), or `error`. The bound properties are written as the attributes `bind:value` (the empty String for a nullish value, otherwise the String of the value, [[ref:bind.value.initial]]) and `bind:checked` (`true` or `false`, ToBoolean of the value, [[ref:bind.checked.initial]]).

The canonical DOM merges adjacent text nodes, drops empty ones, sorts attributes by name, writes `class` as its sorted distinct tokens and `style` as its sorted declarations, and prefixes the tags of SVG and MathML elements, so that what the specification leaves implementation-defined (attribute order, class order, the text of the style attribute) does not show. A `class` attribute without tokens is written `class=""`: the model has one only for a `class` attribute without a value on an element without `class:` directives ([[ref:attr.class.static-empty]]); an empty `style` attribute is omitted. The markup of an HTML tag is written as the text that the HTML parser makes of it, when it is plain text: no `<`, and each `&` either starts one of `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;`, `&#39;` or is followed by a character that cannot start a character reference. For other markup the step is an `error`, since the model does not parse HTML.

## Generated tests {#sec-annex-d-render-tests}

`node tools/gen-lean-tests.js` enumerates small programs of the modelled subset in 20 families (text runs, attributes, `class`, `style`, `#if`, keyed and unkeyed `#each`, `#each` fallbacks, `#key`, `#await` of non-thenables, snippets and render tags, components with props and snippets, `svelte:element`, `svelte:boundary`, `@const`, `@html`, mixed fragments, click handlers with `svelte:window`, `svelte:document` and `svelte:body`, two-way bindings, `svelte:head`, and transitions), each with a list of steps for its state variables. It asks the executable for the expected DOM of every step and writes one test per program into `tests/suite/90-formal-render/` (kind `runtime`, modes `client` and `hydrate`; `client` only when a boundary fails during the mount, or when the server would render an `svg` element with HTML content, which the HTML parser moves out of the `svg` element). The test mounts the component, then for each step sets the state, flushes, and compares the canonical DOM of its `<output>` element with the model's, and checks node identity: an element whose identity the model keeps is the same DOM node, an element the model creates is a new one, and for a kept element whose content is a single text run or HTML tag, its text nodes are the same nodes when the model keeps the identity of that content ([[ref:markup.expression-tag.update]], [[ref:html-tag.update]]) and new nodes when it does not. A program without `class:` directives also compares empty `class` attributes; with directives they are ignored, since whether an empty `class` attribute remains after an update is implementation-defined ([[ref:class.no-attribute]]). The new families add these checks:

- **events**: after each step, the test clicks every element of `<output>` and compares the labels that the handlers `H(label, stop)` log with `clicks` (some handlers stop propagation for some states, and `svelte:window` always has a handler, so a click that does not reach it shows a stop); some programs have a handler whose value is null for some states ([[ref:event.handler.nullish]]), and some have two instances of a child component with a `svelte:window` handler, the first of which is created when `f` becomes true, so that its listener is added after that of the second ([[ref:event.special.parent-first]]);
- **binding**: a step either assigns the state with the button, or sets the `value` or `checked` property of a bound input and dispatches `input` or `change`; for such a step the model computes the state that the binding writes, and the generator checks that it is the state it assigns in its own bookkeeping; the checkbox is bound to a Boolean or to an integer (ToBoolean, [[ref:bind.checked.initial]]), and the bound String is null at some steps ([[ref:bind.value.initial]]); the canonical DOM of an input writes its bound property as `bind:value` or `bind:checked` and leaves out the content attributes `value` and `checked`, which server rendering outputs ([[ref:bind.value.property]]);
- **head**: after each step, the canonical DOM of the elements of `document.head` with a `data-gen` attribute is compared with `head`, and `document.title` with `title`; some programs have two title elements, whose title texts change exactly when the state they show changes, since whether a title element whose state changes without changing its title text assigns `document.title` is implementation-defined ([[ref:svelte-head.title.client-several]], [[ref:svelte-head.title.client-unchanged]]);
- **transition**: the elements of the `#if` branches or keyed `#each` items have a `transition:` with a `css` function of 100 ms; after each step the test checks that the elements the model removes are still in `<output>` ([[ref:transition.outro.wait]]), advances the animation clock by one second, checks that they are gone, and compares the DOM and the identities as for the other families. These checks use the model's element identities, not `observe`. An intro is checked only through the final DOM (its inline style is gone after it finishes, [[ref:transition.run.fill]]); this is observable in the test harness because its polyfill of the Web Animations API writes the keyframes into the `style` attribute, while a browser applies them without changing the attribute.

Each test carries one requirement id, chosen among the candidates of its family whose condition the program and its steps satisfy, computed from the values of the steps and the model's output: for example `svelte-boundary.catch.render` only when the boundary fails during the mount, `html-tag.nullish` only when the value is nullish at some step, `each.keyed.order` only when two retained keys change their relative order. A program that exercises none of them is not written. The generator also checks that `html` and `rendered` agree for every step without a failed boundary, which is `update_view` on that program.

Everything is deterministic for a seed (`--seed`, default 1); `--count` is the number of programs per family (default 30, with which the suite is generated: 590 tests, since 10 transition programs change no element and are not written), `--model` the command that runs the model, to which the generator appends `render` (default `formal/lean/.lake/build/bin/svelte-model`), and `--check` compares a fresh generation with the files in place. The tests run with `node tests/harness/run.js suite/90-formal-render`.

## Simplifications {#sec-annex-d-render-simplifications}

- **Transitions, animations, actions and attachments** are dropped by lowering: `render`, `mount` and `update` describe the DOM once every transition has completed, and actions and attachments do not change it. Transitions in progress are the overlay of [[ref:sec-annex-d-render-transitions]], whose runs are a parameter, not derived from the template, and whose theorems follow from its definition. The separate machine of [[ref:sec-annex-d-render-motion]] models transitions on the fake clock for `#if` blocks, and AnimateEachUpdate and `flip` as functions, with its own simplifications ([[ref:sec-annex-d-render-motion-simplifications]]).
- **Bindings.** Only `bind:value` on `input` (without a dynamic, `number` or `range` type) and `textarea`, and `bind:checked` on checkbox inputs, are modelled, as an attribute that holds the bound property as a String (the value, or the empty String for a nullish value; ToBoolean of the value); `bind:value` on `select`, the conversions of number inputs, groups, `bind:this`, the other bindings, bindings of components and of special elements, and the timing details of [[ref:sec-bind-runtime]] (focused inputs, deferred resynchronisation, the nullish value that is kept while the input is empty) are not. The DOM-to-state direction is the Set of `bind_roundtrip` in the reactivity model and, in the executable, an event step that sets a state of the root scope; it is not a step of `update`.
- **Events.** Event attributes are listeners whose values are opaque (a nullish value adds none); `dispatch` describes the bubble phase of one dispatch of a bubbling event along the event path; capture, non-bubbling events, `disabled` elements, native and managed listeners other than those of the special elements, `currentTarget`, exceptions in handlers, `on:` and spread attributes are not modelled. A handler changes state only through the writes of `event_then_flush`; in the executable, handlers only log.
- **Special elements.** `svelte:window`, `svelte:document` and `svelte:body` contribute their event attributes only (no bindings, actions or attachments), with their listeners in the order of creation of the special elements; `svelte:head` contributes its content, placed in document order of the `svelte:head` elements (not in the order of [[ref:sec-svelte-head-order]] when it differs), and the canonical DOM leaves out its title elements, whose texts give the `title`; a title element assigns `document.title` when its title text changes, not when the values it reads change without changing it (one of the behaviors that [[ref:svelte-head.title.client-unchanged]] allows; the reference also assigns it in the second case, so the generated programs avoid it); how the content is inserted into `document.head` relative to other nodes, and its hydration are not modelled; of `svelte:options`, the lowering of [[ref:sec-annex-d-render-unify-ns]] reads `namespace` and `preserveWhitespace`.
- **Attributes.** Every attribute is a content attribute with a String value; properties (such as `value` of inputs), non-String values other than those of `data-` and `aria-` attributes, and custom elements are not modelled. For `svelte:element`, the attributes are applied as for an element with a spread attribute: every value is evaluated first, so an attribute without a value is `true`, and a `class` value is converted with ToClassValue also when it is quoted; the other steps of ApplySpreadAttributes (properties, `$$` names, boolean attributes) are outside the model like the corresponding cases of regular elements.
- **Inline style.** The `style` attribute is parsed with a simple `;` and `:` split, without CSS comments, strings or escapes.
- **Template expressions are pure.** An assignment in a template expression is a model error, and the heap after an evaluation is discarded.
- **Fine-grained effects.** `update` evaluates every expression of the instance again; with `effCtx` each evaluation returns the output of the effect that evaluates it at its last run, so `dom_after_flush_current` covers the runtime's fine-grained updates when every evaluated expression has a served effect. The effects are given by a wiring that is a hypothesis, and that coverage is the hypothesis `hok` ([[ref:sec-annex-d-render-not-proved]]): the model does not build the effect tree of a template (in the examples every effect is at the top level of the graph, also the render effect inside an `#if` branch), and how often an expression is evaluated is not modelled.
- **Render tags** call a snippet named by an identifier, or a conditional expression whose branches are snippet identifiers or nullish, lowered to an `#if` block ([[ref:sec-annex-d-render-unify-rcall]]); other callees (member expressions, snippets as values) are outside the model. The branch slots of [[ref:sec-annex-d-render-components]] model a render tag whose callee selects one of several snippets, for the instances it creates and destroys.
- **Components** are resolved by name at lowering; dynamic components, rest props, `$bindable`, and props that change their identity are not modelled. A prop is the value of its attribute in the parent's scope, or the value of its fallback expression when the attribute is absent or its value is undefined, evaluated in an empty scope at every update (the memoization of [[ref:props.fallback.memo]] and the laziness of [[ref:props.fallback.lazy]] are not observable for pure fallback expressions). Dynamic components, context, the lifecycle functions, `mount` and `unmount` are modelled apart from `render` by the instance tree of [[ref:sec-annex-d-render-components]], and `$bindable` by a small model there.
- **Snippets** close over the scope of the fragment that declares them, after its `@const` tags.
- **Await blocks** observe the settlement of a thenable through the environment (`Env.settled`), not through the microtask queue, and `update` keeps the then clause when the value is in the same state: for a new thenable that has settled, the spec first shows the pending fragment ([[ref:await.pending]]) and then creates the then clause anew ([[ref:await.fulfilled]]), so the model keeps nodes that the runtime recreates. The tiny oracle has no thenables, so the generated tests use non-thenable values only.
- **HTML tags** are raw strings; their nodes are not parsed, and the executable handles plain text only ([[ref:sec-annex-d-render-executable]]). When the new value is strictly equal to the old one, the model keeps the identity of the nodes and recomputes their String from the value; the specification leaves the DOM unchanged. The two differ only for a value whose String changes while it stays the same value, which the model's pure, heap-free evaluation excludes.
- **Namespaces and white space** in `SvelteRender/Lower.lean` are approximations of [[ref:sec-elementnamespace]] and [[ref:sec-cleanfragmentnodes]] for the programs of the generator; the executable uses the lowering of [[ref:sec-annex-d-render-unify]] instead, with its own simplifications ([[ref:sec-annex-d-render-unify-simplifications]]). Lowering implements steps 1, 3 and 5 of CleanFragmentNodes and preserves white space inside `pre` and `textarea`; it does not remove the leading line feed of step 7, does not read the compile options `preserveWhitespace` and `preserveComments`, computes `removable` from the parent element only (so the fragments of blocks inside SVG, and the descendants of an SVG `text` element, are not distinguished), and takes the namespace of an element from `svg`, `math` and `foreignObject` only. The static namespace of a `svelte:element` is that of a text `xmlns` attribute, or else the namespace of its fragment as computed for regular elements (so the `namespace` compile option inside components and snippets is not read); its element is created in the namespace of ElementCreationNamespace, whose step 1 (an `xmlns` expression) is outside the model.
- **Boundaries.** A failed boundary stays failed until `reset`, which `render` and `update` never call ([[ref:svelte-boundary.reset]] is not modelled by them); `update_view` excludes failed boundaries, and `boundary_failed_view` describes them locally. The `pending` snippet is dropped, which is what the client does outside async mode ([[ref:svelte-boundary.pending-sync]]); async mode, the `onerror` and `failed` attributes, `transformError`, and errors thrown asynchronously are not modelled by `render`. Only thrown JavaScript values (`Err.js`) are caught; model errors are not. The reset function, `onerror`, `transformError` and failed boundaries in hydration are transcribed by a small model of [[ref:sec-annex-d-render-components]] whose laws follow from its definitions; it is not connected to `render`.
- **Identities.** A `NodeId` is a generation and a path; it identifies a node within a run of the model, not a DOM node of an implementation.
- **Recursion bound.** Components and snippets are expanded up to `fuel` levels; a deeper program is a model error. The bound is not part of the semantics: a result that is not a model error is the same at every larger bound (`render_stable`, [[ref:sec-annex-d-render-components-theorems]]).
- **The tiny oracle** has integers only (no fractions, NaN or Infinity), values without identity, and no calls other than `Array.from`.
- **Server rendering and hydration** are not in the model; the generated tests also run in `hydrate` mode, where the reference runtime hydrates server-rendered HTML before the first update.

## Transitions and animations on the fake clock {#sec-annex-d-render-motion}

The files `SvelteRender/Motion*.lean` model chapter 13 ([[ref:sec-transitions]]) and the functions of `svelte/transition` and `svelte/animate` ([[ref:sec-svelte-transition]], [[ref:sec-svelte-animate]]) apart from `render`, `mount` and `update`, over an ordered field `F` (the executable uses `Rat`; IEEE 754 rounding is not modelled). The easing, `css` and `tick` functions of a configuration, the rectangles and the computed styles that the functions read are parameters, and each theorem states the hypotheses it needs of them.

- **One run** (`MotionRun.lean`). `Config` is a configuration with its defaults ([[ref:transition.config.defaults]]); `startTiming c target t1 s` is the timing that StartRun gives to a run started at clock time `s` from progress `t1` ([[ref:sec-startrun]]), and `Timing.progress` is RunProgress at a later time ([[ref:sec-runprogress]]); `keyframeProgress` is the progress values of TransitionKeyframes ([[ref:sec-transitionkeyframes]]).
- **The machine** (`MotionMachine.lean`). The template `TNode` has elements with transition directives (`TDir`: [[Intro]], [[Outro]], [[Global]] and a configuration) and `#if` blocks, at any depth, including elements at the top level of the component. `mount C intro` instantiates the template with every condition false and IntrosEnabled set to the intro option `intro` ([[ref:sec-transition-intro-option]]); `instList` creates content and returns the managers whose intro MaybeScheduleIntro schedules, with the decision `schedulesIntro` ([[ref:sec-maybescheduleintro]]). The state `MSt` holds the transition managers ([[ref:sec-transition-manager]]), the runs with their phase (waiting for the delay, playing, finished), counterpart, [[Aborted]], whether [[OnFinish]] is active and whether their Web Animation applies styles ([[ref:sec-transition-run-record]]), the pending removals of PauseTransitions, the `inert` elements and the log of each element (calls of the transition function, transition events, `tick` calls with their progress). `setVar` is a flush that changes conditions: the blocks are updated in document order and add a branch (MaybeScheduleIntro, [[ref:sec-maybescheduleintro]]), remove it (PauseTransitions with the removal as `done`, [[ref:sec-pausetransitions]]) or select it again while it is being removed (ResumeTransitions, [[ref:sec-resumetransitions]]), with TransitionIn, TransitionOut, RunTransition, StartRun, FinishRun, AbortRun, DeactivateRun, ResetRun and StopTransitions as in [[ref:sec-intros-outros]] and [[ref:sec-transition-run]]. `frame T` is an animation frame at clock time `T`: the runs whose delay ends or whose animation finishes by `T` start or finish at their times, in order, and then `tick` is called for the runs that play.
- **Animations and the library** (`MotionLib.lean`). `animates` is the selection of AnimateEachUpdate and ApplyAnimation ([[ref:sec-animateeachupdate]], [[ref:sec-applyanimation]]); `flipDx`, `flipDy`, `flipDsx`, `flipDsy` and `flipTx` are steps 3 to 12 of `flip` ([[ref:sec-animate-flip]]); `fadeCss`, `flyCss`, `scaleCss`, `blurCss`, `slideCss` and `drawCss` are the numbers of the declarations of the functions of [[ref:sec-svelte-transition]]; `xRecord` and `xDeferred` are MakeCrossfadeTransition on the shared maps, and `xfadeTx` the transform of CrossfadeConfiguration ([[ref:sec-transition-crossfade]]).

### Theorems {#sec-annex-d-render-motion-theorems}

About one run ([[ref:sec-transition-reversal]]): a run starts at the progress of the run it replaces (`progress_start`), ends at its target (`progress_end`, `progress_continuous_end`), and a reversed run lasts the proportional part of the duration and keeps the speed of a full run:

```lean
theorem reverse_intro_to_outro_dur (c : Config F) (p s : F) :
    (startTiming c 0 p s).dur = c.duration * fabs p
theorem reverse_outro_to_intro_dur (c : Config F) (p s : F) :
    (startTiming c 1 p s).dur = c.duration * fabs (1 - p)
theorem linear_intro_speed (c : Config F) (t1 s T : F) (hlin : c.easing = fun t => t)
    (hdur : 0 < c.duration) (ht1 : t1 < 1) (hT : T < (startTiming c 1 t1 s).endsAt) :
    (startTiming c 1 t1 s).progress T = t1 + (T - s) / c.duration
theorem progress_bounds (c : Config F) (target t1 s T : F) (htg : target = 0 ∨ target = 1)
    (h0 : 0 ≤ t1) (h1 : t1 ≤ 1) (hs : s ≤ T)
    (he : ∀ x : F, 0 ≤ x → x ≤ 1 → 0 ≤ c.easing x ∧ c.easing x ≤ 1) :
    0 ≤ (startTiming c target t1 s).progress T ∧ (startTiming c target t1 s).progress T ≤ 1
theorem keyframes_first_last (tm : Timing F) (n : Nat) (hn : 0 < n) (h0 : tm.easing 0 = 0)
    (h1 : tm.easing 1 = 1) :
    (keyframeProgress tm n).head? = some tm.t1 ∧
      (keyframeProgress tm n).getLast? = some tm.target
```

(`linear_outro_speed` is the same for outros.) About which transitions an update starts: `tOf`, the TransitionsOf of the machine, equals the declarative definition of [[ref:sec-transitionsof]] (`tOfSpec`: the managers of the elements of the branch outside content being removed whose directive is global or whose element is directly in the branch), so a global outro plays for every removed branch that contains its element and a local one only for the branch it is directly in; and the decision `schedulesIntro` that `instList` applies to each directive plays a local intro exactly when the innermost scoping block has completed its first run or there is none ([[ref:transition.intro.local]]); every manager that `instList` returns satisfies MaybeScheduleIntro, and `mount` with the intro option false starts no run and logs nothing ([[ref:transition.intro.mount-option]], [[ref:transition.intro.hydrate-option]]):

```lean
theorem tOf_eq_spec (S : MSt F) : ∀ (direct : Bool) (ts : List TNode),
    tOf S direct ts = tOfSpec S direct ts
theorem global_in_tOf (S : MSt F) (ts : List TNode) (e : Nat) (bs : List Nat) (m : Nat) (x : MMgr)
    (he : (e, bs) ∈ elemsIn ts) (hon : ∀ b ∈ bs, S.blk b = some .on) (hm : m ∈ mgrsOf S e)
    (hx : S.mgr? m = some x) (hg : x.dir.global = true) : m ∈ tOf S true ts
theorem local_in_tOf (S : MSt F) (ts : List TNode) (m : Nat) (x : MMgr)
    (hm : m ∈ tOf S true ts) (hx : S.mgr? m = some x) (hl : x.dir.global = false) :
    ∃ e, (e, []) ∈ elemsIn ts ∧ m ∈ mgrsOf S e
theorem intro_local (d : TDir) (hi : d.isIn = true) (hg : d.global = false) (inn : Option Bool) :
    schedulesIntro true d inn = true ↔ (inn = none ∨ inn = some true)
theorem instList_sound (ie : Bool) : ∀ (S : MSt F) (inn : Option Bool) (ts : List TNode) (m : Nat),
    m ∈ (instList S ie inn ts).2 → ∃ x, (instList S ie inn ts).1.mgr? m = some x ∧ ie = true ∧
      x.dir.isIn = true ∧ (x.dir.global = true ∨ ((x.el, []) ∈ elemsIn ts ∧ inn.getD true = true))
theorem mount_no_intro (C : MCtx F) : (mount C false).runs = [] ∧ (mount C false).log = []
```

(`removed_not_in_tOf`, `intro_global`, `intro_disabled`, `intro_out_only` and `mount_top_level_intro`, which says that `instList` at the top level schedules the local intros of the elements there, are the other cases.) About removal after the outros ([[ref:transition.outro.wait]]) and interruption ([[ref:transition.outro.resume]]): the closure `decr` of the machine leaves the blocks, the elements and the runs unchanged at its first `remaining` − 1 calls and removes the branch at the last one; a removal that `resumeBranch` cancels stays cancelled through any later sequence of flushes (`setVar`) and animation frames (`frame`), so its closure, called when one of its outros still finishes, does nothing; `resumeBranch` performs TransitionIn for the declarative TransitionsOf; and a run that has finished or been aborted is never due again (so FinishRun runs once per run and no callback of an aborted run is called):

```lean
theorem decr_before_last (C : MCtx F) (S : MSt F) (p : Nat) (x : MPend)
    (hp : S.pends[p]? = some x) (hl : x.live = true) :
    ∀ k, k < x.remaining →
      (decrN C S p k).blks = S.blks ∧ (decrN C S p k).els = S.els ∧ (decrN C S p k).runs = S.runs ∧
        (decrN C S p k).pends[p]? = some { x with remaining := x.remaining - k }
theorem decr_last_removes (C : MCtx F) (S : MSt F) (p : Nat) (x : MPend)
    (hp : S.pends[p]? = some x) (hl : x.live = true) (hr : 0 < x.remaining) :
    (decrN C S p x.remaining).blk x.blk = some .off
theorem resume_never_removes (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode) (x : MPend)
    (hp : S.pends[p]? = some x) (steps : List (Step F)) :
    let S' := runSteps C (resumeBranch C S b p kids) steps
    decr C S' p = S'
theorem resumeBranch_spec (C : MCtx F) (S : MSt F) (b p : Nat) (kids : List TNode) :
    let S' := (S.setPend p (fun x => { x with live := false })).setBlk b .on
    resumeBranch C S b p kids = (tOfSpec S' true kids).foldl (transitionIn C) S'
theorem nextDue_live (S : MSt F) (T : F) (r : Nat) (d : F) (h : nextDue S T = some (r, d)) :
    ∃ x, S.run? r = some x ∧ x.aborted = false ∧
      ((∃ a, x.phase = .wait a) ∨ ∃ tm, x.phase = .play tm)
```

(`decr_cancelled`, `resumeBranch_cancels`, `frame_cancelled`, `setVar_cancelled` and the preservation lemmas `*_cancelled` for each function of the machine complete them. `lastEnd_ge`, `lastEnd_mem` and `outroEnd_reversed` are lemmas on times only: the latest of the end times is not earlier than each and is one of them, and an outro that reverses an intro at progress `p` ends `duration` × `p` after its request and delay; that the machine removes the branch at that time is not proved.) About animations and the library: `animate_run`, `animate_unchanged` and `animate_resumed` unfold `animates`, which restates the selection of AnimateEachUpdate for one item ([[ref:animate.run]], [[ref:animate.run.unchanged]], [[ref:animate.run.resumed]]); `fix_restores` is the arithmetic of the fixing translation and `animation_full` is `startTiming` with `t1` = 0, so the each block is not covered by these proofs. `MotionFix.lean` has the layout as a parameter: the rectangle, the computed size and the computed `position` of an item depend on the inline styles of all items. Then each fixed item gets the size it had before the update took any item out of the layout, whatever the other removed items are (`fix_size`); the items that stay, are positioned or have an animation are unchanged (`fix_other`, [[ref:animate.fix.positioned]]); and in a layout in which a translation moves only its element, each fixed item ends where it was (`fix_place`, [[ref:animate.fix]]). `fix_order_matters` computes a row of three items that share its width, where fixing the items one after the other, as svelte 5.59.2 does ([[ref:sec-annex-f-animate-fix-several]]), gives the second one another width; `flip` is a FLIP transform (at progress 0 the element, laid out in its new box, covers its old box, whatever the transform origin, when one CSS pixel of the element is to.width / clientWidth pixels of the rectangles, which for an element without transformed ancestors means that its clientWidth is its layout width; at progress 1 the transform is the identity); the functions of `svelte/transition` give the natural state of the element at progress 1 and the start state at 0 (`transitions_natural`, `transitions_start`, `fade_monotone`); `crossfade` pairs a node that leaves with `send` and a node that enters with `receive` under the same key, in either order of the deferred configurations, and starts each at the box of the other:

```lean
theorem flip_first (f : FlipIn F) (k : F) (hcw : f.cw ≠ 0) (htw : f.toR.width ≠ 0)
    (hz : f.zoom = 1) (hk : k = f.toR.width / f.cw) :
    placeX f.toR k f.ox (flipTx f 0) 0 = f.fromR.left ∧
      placeX f.toR k f.ox (flipTx f 0) f.cw = f.fromR.left + f.fromR.width
theorem flip_last (f : FlipIn F) : flipTx f 1 = (0, 1)
theorem transitions_natural (o x y opacity start amount v len : F) :
    fadeCss o 1 = o ∧ flyCss o x y opacity 1 = (0, 0, o) ∧ scaleCss o start opacity 1 = (1, o) ∧
      blurCss o amount opacity 1 = (o, 0) ∧ slideCss o v 1 = (v, o) ∧ drawCss len 1 = (len, 0)
theorem crossfade_pairs (s : XState K N) (k : K) (a b : N) (sendFirst : Bool) :
    let s1 := xRecord (xRecord s false k a) true k b
    if sendFirst then
      let (s2, ra) := xDeferred s1 false k
      let (s3, rb) := xDeferred s2 true k
      ra = .counterpart b ∧ rb = .counterpart a ∧ s3.toSend k = none ∧ s3.toReceive k = none
    else
      let (s2, rb) := xDeferred s1 true k
      let (s3, ra) := xDeferred s2 false k
      ra = .counterpart b ∧ rb = .counterpart a ∧ s3.toSend k = none ∧ s3.toReceive k = none
```

(`flip_same`, `crossfade_fallback` and `crossfade_first_last` are the other theorems; the lemmas are `fabs_nonneg`, `fabs_of_nonneg`, `fabs_of_nonpos`, `startTiming_dur`, `natF_nonneg`, `natF_pos`.) `SvelteRender/MotionExamples.lean` checks the machine with `#guard` on small templates: a reversal of an intro at progress 2/5 into an outro of 40 ms, a reversal back, local and global intros of a nested block created in its first run, local and global outros of a nested block, an `in:` branch that goes at once, an `out:` outro aborted by reselection with `tick(1, 0)`, the styles and start time of a delayed intro, local and global intros of elements at the top level with the intro option true and false, and an `out:` outro that reuses the configuration of an aborted one.

### Not proved {#sec-annex-d-render-motion-not-proved}

- **The machine as a whole.** The closure `decr` is proved to remove the branch at its last call, and a cancelled removal is proved to stay cancelled through any later flush and frame. Not proved: that each outro of PauseTransitions calls the closure exactly once, when it finishes, so that the counter reaches zero at the end of the last outro (the clock time `lastEnd`), and that the counter counts each manager of TransitionsOf once; that the intros that `instList` schedules are all the ones MaybeScheduleIntro schedules (only that each of them is one); and that the runs the machine starts are those of the timing theorems. The generated tests check the machine against the reference implementation.
- **Animations.** The selection, measuring, fixing and timing of AnimateEachUpdate are not proved about an each block: the theorems about `animates`, `fix_restores` and `animation_full` restate definitions, and those of `MotionFix.lean` are about the removed items of one update, given as a list, not about the machine.
- **Connection to `update`.** The machine has its own template of elements and `#if` blocks; it is not connected to `render`, `mount` and `update` or to the overlay `observe` of [[ref:sec-annex-d-render-transitions]].
- **Geometry under zoom.** `flip_first` is stated with EffectiveZoom 1 and under the hypothesis that one CSS pixel of the element is to.width / clientWidth pixels of the rectangles; `crossfade_first_last` uses one pixel per CSS pixel, since CrossfadeConfiguration does not read clientWidth. Where a transformed element is drawn (`placeX`) is the host's geometry from CSS Transforms, an oracle of this model, not a clause of this specification. With a zoom other than 1, the model's placement of a transformed element (one CSS pixel is to.width × zoom / clientWidth pixels of the rectangles) does not cancel the transform origin unless the size does not change or the origin is at the left and top edges; whether that placement is what hosts do with CSS `zoom` is a matter of the host, not modelled, so no claim about `flip` under zoom is made beyond its formula ([[ref:lib.animate.flip.zoom]]), which the generated tests check.
- **Text of declarations.** ParseTransitionCss and the CSS text that `css` returns are not modelled: the functions of the library are their numbers.

### The executable {#sec-annex-d-render-motion-executable}

`svelte-model motion` reads a template (`prog`: elements with directives and `#if` blocks, nested at most 64 levels deep), the intro option (`intro`, default true), the configurations (`cfgs`: delay, duration, the name of an easing function of `svelte/easing` without `Math`, and whether `css` and `tick` are present) and steps (`set`: a flush that sets a condition; `until`: animation frames at every clock time at which a run starts or finishes, up to a time, and at that time). It writes each step with the elements in the document, the `inert` elements, the elements with transition styles and the state of the blocks, the log of each element with exact rational times and progress values, the start times of the runs, the starts and ends that the clock or a flush triggered (with whether a start reads the progress of a counterpart that plays, and whether it happened in a flush), each run with whether it reverses an unfinished run of the same manager, and the outros of `out:` directives that reuse the configuration of an aborted outro. With `lib`, it writes the numbers of the declarations of `fade`, `fly`, `scale`, `blur` or `draw`, or of `flip`, at given progress values for given host values.

### Generated tests {#sec-annex-d-render-motion-tests}

`node tools/gen-lean-render-motion-tests.js` (`--seed`, default 1, `--count`, default 40, `--model`, `--check`) writes into `tests/suite/90-formal-render-motion/` two families:

- **motion** (40 tests, modes `client` and `hydrate`): random templates of up to three levels of `#if` blocks, sometimes with an element at the top level of the component, whose elements have `transition:`, `in:`, `out:` or `in:` with `out:` directives, local or global, with delays, durations (0 included), easing functions, `css` and `tick`, and random scenarios of toggles at random clock times. The test clicks the buttons and calls `raf.tick` at the times of the model, and after each step compares the elements in `<output>`, the `inert` elements and the elements with an inline `opacity`; at the end it compares the log of each element (calls of the transition functions, transition events, and `tick` calls with their progress rounded to 4 places, as a sorted list per clock time). The model is run with the intro option true for `client` (the default of `mount`) and false for `hydrate` (the default of `hydrate`), which differ when a top-level element has an intro. Each test lists the requirements its scenario exercises, computed from the runs of the model (a reversal is a run that replaces an unfinished run of the same manager; an immediate removal and a resumption are changes of the state of a block in a flush). The tests install an `inert` property that reflects the `inert` attribute, as the tests of [[ref:transition.outro.inert]] do. `tick` calls at a clock time at which a run of the same element starts are left out on both sides, calls of the transition function at the request of an `out:` outro that follows an aborted outro of the same element (implementation-defined, Annex E) are left out on both sides, and the inline styles of elements with separate `in:` and `out:` directives that both have `css` are not compared.
- **lib** (20 tests, mode `client`): `fade`, `fly`, `scale`, `blur` and `flip` called on an element with a given computed opacity, transform origin, client size and `currentCSSZoom`; the numbers in the declarations that `css(t, 1 - t)` returns at six progress values, and for `flip` the argument of the duration function, are compared with the model.

The generator does not write scenarios that the conformance harness cannot compare: times that are not integers (its Web Animations polyfill rounds durations), progress values whose rounding could depend on floating point, two runs that start or finish at the same clock time (their order is that of the polyfill's animations), and runs whose delay ends in an animation frame while they replace a run that plays. In the last case, the polyfill updates the animations of a frame one after the other, so the run reads the progress of the run it replaces from the previous frame. Reversals by runs without delay, which start in the flush that requests them, are written; and when a run of an element with separate `in:` and `out:` directives is cancelled, the polyfill clears the inline properties that the other run also applies, which a browser does not do. About two scenarios in five are quick: they use the linear easing and toggle conditions while runs play, so that reversals happen at integer times. With the default options, all 60 tests pass against the reference implementation, 5 of them with reversals of an intro into an outro and 4 with reversals of an outro into an intro; the generator was also run with seeds 2 to 5 and 80 scenarios each, all of which pass.

### Simplifications {#sec-annex-d-render-motion-simplifications}

- **Blocks.** The machine has `#if` blocks without `:else` only; each, await and key blocks, render tags, dynamic components, `svelte:element` and components are not in it. Outro groups of each blocks ([[ref:transition.outro.each-group]]) are covered only by the counter and timing theorems, not by the machine.
- **Updates.** A flush changes one condition; a condition inside a branch that is being removed is not updated (the generator avoids such scenarios); every condition is false at the mount, so the intro option of `mount` and `hydrate` ([[ref:sec-transition-intro-option]]) affects only the elements at the top level of the component, and its cases with `experimental.async` and nested calls of `mount` are not modelled.
- **Microtasks.** What RunTransition defers to a microtask happens in the flush that requested the run; deferred configurations ([[ref:sec-transition-deferred]]) are not in the machine (crossfade's maps are modelled apart), and the transition function is assumed not to throw ([[ref:transition.fn.error]]).
- **Frames.** Whether `tick` is called in a frame at the clock time at which a run starts is not modelled; the progress of an aborted run is not used by the machine.
- **Values.** Numbers are exact; the transition function returns a fixed configuration per directive (its parameters and function reference are not evaluated, so [[ref:transition.name.lazy]] and [[ref:transition.params.lazy]] are not covered); `css` is the presence of styles, not their text; the teardown view of outros ([[ref:transition.outro.teardown-view]]) is not modelled.
- **Animations.** AnimateEachUpdate is modelled as its selection for one item and the arithmetic of the fixing translation; the each block, measuring, the timing of the animation run and its abortion ([[ref:animate.abort]]) are not; `flip_first` assumes an effective zoom of 1 and one CSS pixel per to.width / clientWidth pixels.

## Bindings, events and element directives {#sec-annex-d-render-bindings-events}

Five files of `SvelteRender` model what [[ref:sec-annex-d-render-simplifications]] leaves out of `render` for chapters 11, 12, 14 and 16: the dispatch of one event through native, managed and delegated listeners, the two-way binding laws, `bind:this`, component prop bindings, bindings of server-rendered inputs at hydration, and the order and lifecycle of `use:` and `{@attach}`. They are separate models: they do not change `render`, `mount` or `update`, and the theorems of the earlier clauses do not use them. Every value of JavaScript is a parameter `V`; what the definitions need of it (strict equality, SameValue, SameValueZero, ToBoolean, ToString, the conversion of a number input, the `includes` test of a checkbox group) is an oracle structure `BOracle`, and the laws the theorems need of the oracle are hypotheses (`BLaws`), not axioms. The executable's oracle satisfies them (`oracle_laws`). The theorems use only `propext`, `Classical.choice` and `Quot.sound` (`SvelteRender/AxiomsBindEvents.lean`).

| File | Content |
|---|---|
| `SvelteRender/BindEventsDispatch.lean` | listeners `Lis` (native, managed, delegation root), path nodes `DNode`, `domDispatch` (capture phase, then target and bubble phase, with DispatchDelegated at each root), and the dispatch theorems |
| `SvelteRender/BindEventsBindings.lean` | `BOracle`, `BLaws`, binding accessors (`Accessors`, `placeAcc`, `memberAcc`, `propAcc`), `TwoWay` bindings with `setup` and `step`, the bindings `textValue`, `numberValue`, `checked`, `content`, `radioGroup`, `checkboxGroup`, `selectSingle`, read-only bindings, `bind:this` (`thisRun`, `thisDestroy`) and hydration of `bind:value` and `bind:checked` |
| `SvelteRender/BindEventsDirectives.lean` | ApplyAttachment (`attachStep`, `attachRun`), ApplyAction (`actionRun`), effect trees `ETree` with their tree order and teardown order, templates with directives `DTree`, `applyOrder` and `destroyOrder` |
| `SvelteRender/ActionOrder.lean` | when the `update` calls of actions run in a flush (`run`) |
| `SvelteRender/BindEventsCommand.lean` | the values `JV` of the generated tests, their oracle with `oracle_laws`, and the subcommand `bind-events` ([[ref:sec-annex-d-render-bindings-events-executable]]) |
| `SvelteRender/AxiomsBindEvents.lean` | the axiom audit of the theorems of the five files |
| `tools/gen-lean-render-bindings-events-tests.js` | the test generator ([[ref:sec-annex-d-render-bindings-events-tests]]) |
| `tests/suite/90-formal-render-bindings-events/` | its generated tests |

### Dispatch {#sec-annex-d-render-bindings-events-dispatch}

An event path is a list of nodes from the target outwards; a node has listeners in the order in which they were added (`native type capture h`, added with `addEventListener`; `managed type capture h`, added with AddManagedListener ([[ref:sec-addmanagedlistener]]), which skips the call when a delegated handler stopped propagation at its node; `root type`, the listener of a delegation root, [[ref:sec-createdelegationroot]]), the delegated handlers of SetDelegatedHandler ([[ref:sec-setdelegatedhandler]]), whether it is `disabled` and whether it is the `document` or `window` (`global`). `domDispatch E bubbles` runs the capture phase on the nodes from the outermost to the target, the target included, then the bubble phase on the target and, if `bubbles`, the other nodes outwards, checking the stop flag before each node as the DOM does. A root listener runs DispatchDelegated ([[ref:sec-dispatchdelegated]]): the walk starts at the node recorded in [[DelegationHandledAt]] when there is one (inclusive) and at the target otherwise, records [[DelegationHandledAt]] and [[DelegationStoppedAt]] as path indices, and does not walk past the index of the root. The handlers in `E.stops` call `stopPropagation`. The log records, for each call, the handler, the node at which it runs, the node of the listener that ran it, its kind and phase.

```lean
theorem capture_first (E : DEnv V) (bubbles : Bool) :
    ∃ A B, (domDispatch E bubbles).log = A ++ B ∧
      (∀ c ∈ A, c.capture = true ∧ c.kind ≠ .delegated) ∧ (∀ c ∈ B, c.capture = false)

theorem nonbubbling_no_delegated (E : DEnv V) :
    ∀ c ∈ (domDispatch E false).log, c.kind ≠ .delegated

theorem delegated_path_order (E : DEnv V) (bubbles : Bool) :
    ((delegs (domDispatch E bubbles).log).map (·.node)).Pairwise (· < ·)

theorem native_before_delegated (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hc : c.kind = .delegated) :
    ∀ d ∈ B, d.kind ≠ .delegated → c.node < d.at_

theorem disabled_skipped (E : DEnv V) (bubbles : Bool) (i : Nat) (n : DNode V)
    (hn : E.path[i]? = some n) (hi : i ≠ 0) (hd : n.disabled = true) :
    ∀ c ∈ (domDispatch E bubbles).log, c.kind = .delegated → c.node ≠ i

theorem stop_confines (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hc : E.stops c.h = true)
    (hA : ∀ d ∈ A, E.stops d.h = false) : ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture

theorem stop_delegated (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hk : c.kind = .delegated)
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    ∀ d ∈ B, d.kind ≠ .delegated
```

Capture listeners run before every bubble-phase listener and delegated handlers are never capture calls ([[ref:event.delegate.capture-first]], [[ref:event.attr.capture]]); a non-bubbling event runs no delegated handler ([[ref:event.delegate.bubbles-only]]); delegated handlers run in path order ([[ref:event.delegate.path-order]]); a native or managed listener that runs after a delegated handler runs on a node outside the node of that handler, which is [[ref:event.delegate.after-native]] read from the other side; a disabled element other than the target runs no delegated handler ([[ref:event.delegate.disabled]]). After the first handler that stops propagation, only listeners of the same node and phase run (`stop_confines`), and when that handler is a delegated handler, no delegated handler runs after it, neither those of the nodes further out nor those that another listener of the boundary would run (`stop_delegated`, by the invariant `Clean`: the stop flag stays set and [[DelegationStoppedAt]] stays the boundary, so steps 2 of DispatchDelegated and 1.b of AddManagedListener skip them). The two theorems together are [[ref:event.delegate.stop]] and the first sentence of [[ref:event.delegate.stop-managed]].

`delegation_eq_dispatch` connects the model with `dispatch` of [[ref:sec-annex-d-render-events]], which is the subject of the first item of [[ref:sec-annex-d-render-not-proved]] (**Dispatch**): for an application path (`appPath`: the elements with their event attributes as delegated handlers, `gap` plain nodes, the mount target as the one delegation root, then `body`, `document` and `window` with the managed listeners of the special elements), a bubbling event of a delegated type runs exactly the handlers that `dispatch` gives, when each element has at most one handler for the type:

```lean
theorem delegation_eq_dispatch (stops : V → Bool) (type : String) (els : List (EData V))
    (gap : Nat) (body doc win : EData V) (hne : els ≠ [])
    (h1 : ∀ d ∈ els, (handlersOf type d).length ≤ 1) :
    (domDispatch ⟨appPath type els gap body doc win, type, stops⟩ true).log.map (·.h) =
      dispatch stops type (els ++ [body, doc, win])
```

### Two-way bindings {#sec-annex-d-render-bindings-events-twoway}

A binding is a `TwoWay V E`: `read`, the value that the binding's event assigns from the element state `E`, and `effect`, the element state that the binding effect makes for a bound value. Bound values are read and written through `Accessors` (BindingAccessors, [[ref:sec-bindingaccessors]]), with the lens laws for a place (`place_put_get`, `place_get_put`, `place_put_put`, `place_set_other`) and the key evaluated when the member is written (`member_set_current_key`). The chain of component prop bindings reads and writes the outermost place (`prop_chain`, [[ref:sec-component-bindings]]) and a bound prop wins over a value prop of the same name in either order (`props_bound_wins`); both restate their definitions (`propAcc` is the parent's accessors, and `propValue` lets a bound entry win), so they are definitional models of [[ref:bind.component.get]], [[ref:bind.component.set]] and [[ref:bind.component.precedence]], checked by the generated tests. `setup` runs the binding effect once; `step` is an assignment by the program (followed by the binding effect) or a change of the element followed by the binding's event (whose assignment the binding effect then sees). The laws are `NoEcho` (the effect of the value read from an element keeps the element: no echo after user input), `Idem` and `Faithful eq` (reading the element after the effect gives a value `eq` to the bound value).

```lean
theorem twoWay_sync {S E : Type} (B : TwoWay V E) (A : Accessors S V) (hI : B.Idem)
    (s0 : S) (e0 : E) (steps : List (Step S E)) :
    let r := steps.foldl (step B A) (setup B A s0 e0)
    B.effect (A.get r.1) r.2 = r.2

theorem user_roundtrip {S E : Type} (B : TwoWay V E) (A : Accessors S V) (hN : B.NoEcho)
    (hPG : ∀ v s, A.get (A.set v s) = v) (x : S × E) (e' : E) :
    A.get (step B A x (.user e')).1 = B.read e' ∧ (step B A x (.user e')).2 = e'

theorem assign_roundtrip {S E : Type} (B : TwoWay V E) (A : Accessors S V) (eq : V → V → Bool)
    (hF : B.Faithful eq) (x : S × E) (f : S → S) (e0 : E) (hv : A.get (f x.1) = B.read e0) :
    eq (B.read (step B A x (.assign f)).2) (A.get (step B A x (.assign f)).1) = true
```

After any sequence of steps the element is what the effect makes of the bound value ([[ref:bind.runtime.update]]); since `setup` and `step` end with the binding effect, `twoWay_sync` follows from `Idem` alone. User input assigns what the element shows and is not echoed back ([[ref:bind.value.input-event]], [[ref:bind.property.bidirectional]]); an assignment of a value that some element state shows is shown. The bindings prove their laws from `BLaws`: `textValue_laws` (NoEcho, Idem and Faithful under strict equality, [[ref:sec-bindvalue]]), `numberValue_laws` ([[ref:bind.value.number]], [[ref:bind.value.number-same]]: no echo when the parsed value is strictly equal to itself, so not for NaN), `checked_laws` ([[ref:sec-bindchecked]], also for `bind:open`, [[ref:sec-bind-open]]), `content_laws` ([[ref:sec-bindcontent]]), `radioGroup_laws` and `checkboxGroup_laws` ([[ref:sec-bindgroup]], for distinct group values under SameValueZero, [[ref:bind.group.order]]), `selectSingle_laws` ([[ref:sec-bindselectvalue]], for distinct option values). `resync_shows_getter` states that a resynchronisation shows the getter's value ([[ref:sec-bindproperty]]). `readOnly_tracks` states that a read-only binding assigns what the element reports ([[ref:sec-bind-runtime-read-only]]); `rstep` is that requirement, with no event or binding kind, so the theorem restates the definition. `this_run_assigns`, `this_move` and `this_no_clobber` state BindThis ([[ref:sec-bindthis]]): the element is assigned, a moved binding clears the previous place only when it still refers to the element, and a teardown does not clear a place that another element has taken. `hydrate_value_eq_mount`, `hydrate_value_user_input`, `hydrate_checked_eq_mount` and `hydrate_checked_user_input` state that hydrating the server output of `bind:value` and `bind:checked` ([[ref:sec-bind-server-rendering]], [[ref:sec-bind-hydration]]) gives what a client mount gives, unless the user changed the input before hydration, in which case the binding assigns the input's value.

### Actions, attachments and their order {#sec-annex-d-render-bindings-events-directives}

`attachRun` runs ApplyAttachment ([[ref:sec-applyattachment]]) over events: a new value of the attachment expression, a re-run of the attachment's effect, the destruction of the element. `attach_same` (a strictly equal function is not applied again, [[ref:attach.same]]), `attach_change` (the cleanup of the old function runs before the new one, [[ref:attach.change]]) and `attach_to_falsy` ([[ref:attach.to-falsy]]) hold; when every call returns a function, `attach_alternates` states that the calls and cleanups of a run alternate, each call cleaned up before the next one and nothing left after the destruction of the element, and `attach_balanced` that a run ending with the destruction has as many cleanups as calls. `actionRun` runs ApplyAction ([[ref:sec-applyaction]]): `action_called_once`, `action_first_update`, `action_update_iff` (update is called for a new parameter exactly when it is present and the parameter is not SafeEquals to the last one passed, [[ref:use.update.comparison]]) and `action_destroy_last`. `ActionOrder.lean` places these calls in a flush of several batches, with the DOM changes of the blocks as parameters: when the blocks render the DOM `view s` for a state s, every `update` call has the value of the parameter expression for some state s and sees the DOM `view s`, also when a user effect made the change (`update_sees_blocks`, [[ref:use.update.after-blocks]], [[ref:lib.attachments.from-action.update-after-blocks]]). That the updates run after the changes of the blocks is step 8 of [[ref:sec-processbatch]], which the definition follows; `order_matters` computes a program on which running them in the traversal, as svelte 5.59.2 does, gives another DOM ([[ref:sec-annex-f-action-update-order]]). The model has no destroyed effects and no blocks created by a block.

An effect tree `ETree` has block or render effects (`node`) and `user` effects with their children. `ETree.pre` is tree order, an effect before the effects it creates ([[ref:sec-effect-ordering]]); `ETree.post` is the order of the teardowns of DestroyEffect, the children of an effect before the effect itself ([[ref:sec-destroyeffect]], [[ref:sec-destroyeffectchildren]]). The two differ when a `user` effect has children (`teardown_example`) and agree when none has (`pre_eq_post_of_flat`). A template of elements with directives, `svelte:element` and components with effects (`DTree`) gives an effect tree `DTree.effects`, which is the effect tree that [[ref:sec-element-directive-application-order]] describes: the effects of the content of an element, then the effects of its directives in source order, except for `svelte:element`, whose directives come first; a component's `$effect`s after its template. `applyOrder` is the tree order of its `user` effects and `destroyOrder` the order of their teardowns:

```lean
theorem children_first (dirs : List String) (cs : List DTree) :
    applyOrder (.el dirs false cs) = (cs.flatMap applyOrder) ++ dirs

theorem svelte_element_first (dirs : List String) (cs : List DTree) :
    applyOrder (.el dirs true cs) = dirs ++ (cs.flatMap applyOrder)

theorem destroy_order_eq (t : DTree) : destroyOrder t = applyOrder t
```

`children_first` and `svelte_element_first` unfold `DTree.effects`, which places the directives after or before the content by definition: they state [[ref:use.order.element]], [[ref:use.order.tree]] and [[ref:use.order.svelte-element]] as definitional models, and the generated tests check them. `destroy_order_eq` ([[ref:use.order.destroy]]) is proved from the teardown order of DestroyEffect: it holds because the `user` effects of the templates create no effects (`effects_flat`).

### Not proved {#sec-annex-d-render-bindings-events-not-proved}

- **Dispatch beyond one root.** `delegation_eq_dispatch` assumes one delegation root that is not `body` (a mount target `document.body` is not covered), no native or managed listeners on the elements, no `disabled` element (`elNode` has none), at most one handler per element, only bubble-phase listeners on `body`, `document` and `window` (`specialNode` has no capture listeners, so `onclickcapture` on `svelte:body`, `svelte:document` and `svelte:window` is not covered), and a path without an `html` node between `body` and `document`. That `dispatch` agrees with `domDispatch` beyond that, and that a managed listener at a node inside the delegation root runs before the delegated handlers of outer nodes ([[ref:event.delegate.managed-boundary]]) for every path, is not proved. The generated tests check paths with `html`, native and managed listeners on the elements and capture listeners on the special elements against the reference implementation; they use no `disabled` element and do not mount on `body`.
- **The oracle.** That `BLaws` holds for the operations of ECMA-262 is not proved: ECMAScript is an external standard and its values are a parameter. The executable's values satisfy the laws (`oracle_laws`), with Arrays and objects compared by identity; the Arrays that a binding creates all have the identity 0 there, which no definition observes.
- **Setup assignments.** That `setup` and the binding effects are those of the runtime is not proved; in particular the assignments at setup ([[ref:bind.checked.nullish]], [[ref:bind.value.default-value]], [[ref:bind.content.nullish]], the initial `undefined` of a `select`) are not modelled in `setup`; `mountChecked` models the first one for hydration.
- **Hydration.** Only `bind:value` and `bind:checked` of an `input` are modelled at hydration; the other bindings, `bind:group` ([[ref:bind.hydrate.group]]) and the removal of the default attributes ([[ref:bind.hydrate.remove-defaults]]) are not.
- **The effect tree of templates.** `DTree.effects` is a definition that follows the prose of [[ref:sec-element-directive-application-order]]; it is not derived from InstantiateRegularElement ([[ref:sec-instantiateregularelement]]) and CreateEffect ([[ref:sec-createeffect]]), and it is not connected to the effect tree of [[ref:sec-annex-d-render-components]]. An earlier version of step 5 of InstantiateRegularElement applied all "the directives of element" before step 6 created the content, which is not the order of [[ref:use.order.tree]]; the `use:` directives and attach tags are now applied in step 7, after the content.
- **Order with the rest of the effect tree.** `applyOrder` covers directives and component effects; their order relative to bindings, event attributes and transitions, and the deferral of actions to after the mount, are not proved.

### The executable {#sec-annex-d-render-bindings-events-executable}

`svelte-model bind-events` reads an object with a `family`: `dispatch` (a path of nodes with `listeners`, `dels`, `disabled` and `global`, a `type`, `bubbles` and the labels that stop propagation; it writes the labels of the handlers that run), `bind` (a binding `kind`, `text`, `number`, `checkbox`, `open`, `content`, `radio`, `checkboxes` or `select`, an initial value, the group or option `values` and `steps`, each `{"assign": v}` or `{"user": e}`; it writes the bound value and the element after the setup and after each step), `order` (a `tree` of elements with `dirs` and `dynamic` and of components with `effects`; it writes `apply` and `destroy`), `attach` (`events`), `action` (`values`, `update`), `this` (which elements bound with `bind:this` to one place are shown, and steps that create or destroy one; it writes the bound value), `props` (a chain of `depth` component prop bindings with a spread property before or after the first binding, and assignments at each level; it writes the value each level reads) and `hydrate` (`bind:value` or `bind:checked` with an initial value and the user's change before hydration; it writes the result of a client mount and of hydration). Arrays of the input get distinct identities in the order in which they are read.

### Generated tests {#sec-annex-d-render-bindings-events-tests}

`node tools/gen-lean-render-bindings-events-tests.js` (`--seed`, default 1, `--count`, default 20, `--out`) writes 110 tests into `tests/suite/90-formal-render-bindings-events/`, all in modes `client` and `hydrate`:

- 20 `dispatch` tests: random trees of elements with `onclick`, `onclickcapture`, native listeners added by attachments in either phase and managed listeners added with `on`, some of which stop propagation, and listeners on `svelte:window`, `svelte:document` and `svelte:body`; a bubbling and a non-bubbling `click` on every element.
- 20 `bind` tests: each binding kind with random assignments and user changes. The text inputs also check that the `value` attribute is absent ([[ref:bind.value.property]], [[ref:bind.hydrate.remove-defaults]]); checkbox groups are also assigned Strings, which BindGroup searches with `String.prototype.includes`.
- 20 `order` tests: random trees with `use:`, `{@attach}`, `svelte:element` and child components with an `$effect`, mounted and then removed; each teardown also checks that its element is no longer connected.
- 10 `attach` tests and 10 `action` tests.
- 10 `this` tests: elements in `{#if}` blocks bound with `bind:this` to one variable, created and destroyed one at a time ([[ref:bind.this.element]], [[ref:bind.this.destroy]]).
- 10 `props` tests: chains of one to three components binding a `$bindable` prop, with a spread property of the same name before or after the first binding, assigned at every level.
- 10 `hydrate` tests: `bind:value` and `bind:checked` with a component placed before the input that changes it as a user would; in client mode the input does not exist yet, so the tests compare with the client mount ([[ref:bind.hydrate.user-input]]).

Every test passes against the reference implementation; so do 990 further tests generated with seeds 2, 3 and 4 and count 60. A nullish initial value of a checkbox group makes the server rendering throw ([[ref:sec-annex-f-group-nullish]]), so the generator does not use such initial values. `node tools/check-lean-tests.js --only render-bindings-events` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-bindings-events-simplifications}

- **Events.** One event type per dispatch; a handler either calls `stopPropagation()` or not: `stopImmediatePropagation()`, which [[ref:event.delegate.stop]] also names and which skips the remaining listeners of the node, is not modelled. `currentTarget`, `passive`, exceptions in handlers, listeners added or removed during a dispatch, handlers in spread attributes ([[ref:sec-applyspreadeventhandler]]), events on components ([[ref:sec-event-callback-props]]), custom elements and the replay of `load` and `error` ([[ref:sec-event-replay-hydration]]) are not modelled.
- **Bindings.** The element state is the bound property only (a String, a Boolean, the checked members, the selected option); `bind:value` of `select multiple` and of `textarea` beyond a text input, `bind:files`, media, dimension and `svelte:window`/`svelte:document` bindings are read-only bindings in the abstract (`RStep`) without their events or timing ([[ref:sec-bind-runtime-events]], [[ref:sec-bind-focused]]); form reset ([[ref:sec-bind-form-reset]]) and development checks are not modelled; the content binding ignores a Set to a nullish value. A new Array of `BOracle.arr` is a function of its elements. For a checkbox group whose bound value is truthy and neither an Array nor a String, Invoke throws a TypeError, which is not modelled. Component prop bindings and read-only bindings are definitional models ([[ref:sec-annex-d-render-bindings-events-twoway]]).
- **Directives.** Attachment keys, attachments in spreads and on components ([[ref:sec-attachment-keys]], [[ref:sec-applyspreadattachments]], [[ref:sec-attach-component]]), the deep read of action parameters ([[ref:sec-deepread]]) and the untracking of their calls are not modelled; attachments and actions are labels compared with strict equality, and whether an attachment returns a cleanup function is a property of the function (`AOracle.returnsFn`), not of each call. The actions, attachments and `$effect`s of `DTree` create no effects of their own.

## Components {#sec-annex-d-render-components}

The files `SvelteRender/Components*.lean` model chapter 15 ([[ref:sec-components]]) where `render`, `mount` and `update` do not: component contexts and context maps, the lifecycle functions, the effect tree that instantiation creates and the order in which flushes and destruction run its user effects, dynamic components, `mount` and `unmount`, `createContext`; and, as small models, `$bindable`, raw snippets, debug tags, declaration tags, the reset and error handling of boundaries and the order of head content. `SvelteRender/ComponentsFuel.lean` shows that the recursion bound of `render` is not part of its semantics.

### The instance tree {#sec-annex-d-render-components-tree}

`SvelteRender/ComponentsTree.lean`. JavaScript is not modelled: an instance script is a list of the statements whose effects chapter 15 specifies (`Stmt`: `setContext`, the logs of `getContext`, `hasContext` and `getAllContexts`, `onMount` with or without a returned function, `onDestroy`, a top-level `$effect` with or without a teardown, `$effect.pre`, a log), context keys are a type `K` with equality (keys modulo SameValueZero, which is an equivalence relation, [[ref:context.key]]) and values a type `V`. A template `Tmpl` has component elements (`comp script body`) and branch slots (`slot s alts`, [[ref:sec-createbranchslot]]): an `#if` block, a dynamic component element ([[ref:sec-instantiatecomponentelement]]) or a render tag whose callee selects one of several snippets (`{@render (k === 0 ? a : b)?.()}`, [[ref:sec-renderrendertag]]), whose key is the value of a state `s` and is compared with SameValueZero; `none` is undefined or null. Every node has a path (`Path`). The definitions follow the abstract operations:

- `inst` is InstantiateComponent ([[ref:sec-instantiatecomponent]]): the script runs (`runScript`, step 4.a) with the context map of GetContextMap ([[ref:sec-getcontextmap]]: created on first use as a copy of `inherit chain`, the map of the nearest component context whose map has been created), then the template in the contexts of the instance (step 4.b), then the deferred user effects of `onMount`, `onDestroy` and `$effect` (step 4.c, [[ref:sec-createusereffect]], [[ref:sec-onmount]], [[ref:sec-ondestroy]]) are appended after the effects of the template. A slot's block effect has the branch of its key.
- `flushL` is TraverseEffectTree and RunUserEffects ([[ref:sec-traverseeffecttree]], [[ref:sec-runusereffects]]) for these effects: the user effects that have not run run in tree order (they read no signal, so they never run again, [[ref:reactivity.effect.no-dependencies]]).
- `updL` runs the block effects of the slots in tree order with new keys: UpdateBranchSlot ([[ref:sec-updatebranchslot]]) keeps the branch of a SameValueZero key, and otherwise creates the new branch (step 3) and then destroys the old one (step 4) with DestroyEffect ([[ref:sec-destroyeffect]]): its DOM is removed (event `removed`), then the teardowns run, children in order, each one's descendants first (`tdL`, [[ref:sec-destroyeffectchildren]]).
- `mount σ caller opt t` is `mount` ([[ref:sec-mount]]): the root context, with the `context` option `opt` as its map and the contexts of the caller (`caller`) as its parent. `step` is a state change followed by `flushSync()`, `unmount` is [[ref:sec-unmount]] without `outro`, and `Reach` are the states of a run: a mount and its flush, then steps.

### Theorems {#sec-annex-d-render-components-theorems}

All theorems hold for every template, every assignment of keys and every run; they are listed in `SvelteRender/AxiomsComponents.lean` (180 theorems) and depend on no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

**Context scoping.** The paths of a template with the scripts on the way are the relation `Loc σ p t c A S` (the instance at `c` has the script `S`, and its ancestors the scripts `A`, from the outermost). Every value that `getContext`, `hasContext` or `getAllContexts` gives in a mounted tree is what the statement gives on the map of the root context with the `setContext` calls of the ancestors applied from the outermost, and then those of the instance's own script that came before it:

```lean
theorem mount_read (σ : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : Tmpl K V) (e : Ev K V) (he : e ∈ (mount σ caller opt t).1)
    (hr : e.isRead = true) :
    ∃ c A S j s, Loc σ [] t c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j))
        (ctxMap (inherit caller) opt)) s = some e
```

`loc_unique` shows that the path determines `A` and `S`, so the map is a function of the event. With the laws of context maps (`SvelteRender/ComponentsMaps.lean`) this gives each requirement: the value is that of the last `setContext` call for the key, the nearest one ([[ref:context.get]], [[ref:context.get.nearest]], [[ref:context.set.own-component]]), or undefined without one ([[ref:context.get.missing]]); only the calls of the ancestors and of the instance itself before the read matter, not those of its descendants, siblings or later statements ([[ref:context.set.no-effect-on-ancestors]]; the content of a slot is instantiated in the contexts of the component whose template has the slot); `hasContext` is true exactly when some call set the key, whatever the value ([[ref:context.has]]); the keys of `getAllContexts` are the inherited ones followed by the new ones in the order of their first call ([[ref:context.all]]):

```lean
theorem cget_applySets (k : K) (xs : List (K × V)) (m : CMap K V) :
    cget k (applySets xs m) = match lastSet k xs with
      | some v => some v
      | none => cget k m
theorem has_applySets (k : K) (xs : List (K × V)) (m : CMap K V) :
    (cget k (applySets xs m)).isSome = true ↔ (∃ v, (k, v) ∈ xs) ∨ (cget k m).isSome = true
theorem ckeys_applySets (xs : List (K × V)) (m : CMap K V) :
    ckeys (applySets xs m) = addKeys (ckeys m) (xs.map Prod.fst)
```

With the `context` option, nothing of the caller's contexts is visible to the mounted tree ([[ref:context.mount-option]]); without it, the tree sees what the calling component sees (`mount_context_parent`, [[ref:component.mount.context-parent]]):

```lean
theorem mount_option_isolation (σ : Nat → Option Nat) (caller₁ caller₂ : List (Option (CMap K V)))
    (m : CMap K V) (t : Tmpl K V) :
    (mount σ caller₁ (some m) t).1 = (mount σ caller₂ (some m) t).1
```

This holds because the model, like the reference implementation (`get_parent_context` tests `c === null`) and step 3 of GetContextMap, which tests whether [[Contexts]] is ~unset~, distinguishes a map that has not been created from a created map without entries. An earlier version of step 3 tested whether [[Contexts]] "is empty"; read literally, with a created map without entries counted as empty, it skipped the empty map that `mount(App, { context: new Map() })` gives to the root context and inherited the caller's entries, which contradicts [[ref:context.mount-option]] (`getContextMap_literal_leaks`, with `inheritLit`). The generated tests `tree-002`, `tree-018` and `tree-042` mount with `context: new Map([])` from a component that set `a` and read `getContext('a')` as undefined in the reference implementation.

**Lifecycle ordering.** The events of an instantiation are in pre-order of the instances (`PreOrd`: the statements of an instance in order, an instance before the instances of its template, these in document order, [[ref:component.instance.order]]), and contain no run of a user effect (`inst_no_run`, [[ref:component.mount.effects-deferred]]; this is definitional, since the scripts of the model create user effects and never run them, so it restates the deferral of [[ref:sec-createusereffect]] step 3 as the model reads it, [[ref:sec-annex-d-render-components-simplifications]]). The first flush runs the callbacks of `onMount` and `$effect` in post-order (`PostOrd`: the instances of the template of an instance, in document order, before the instance, whose own callbacks are in registration order; [[ref:lifecycle.onmount.order]], [[ref:lifecycle.onmount.effect]], [[ref:component.instance.effects-order]], [[ref:reactivity.effect.order-mount]]), each once:

```lean
theorem mount_init_order (σ : Nat → Option Nat) :
    (mount σ caller opt t).1.Pairwise (fun a b => PreOrd a.pos b.pos)
theorem mount_runs (σ : Nat → Option Nat) :
    (flushL (mount σ caller opt t).2).1 =
      (usersL (mount σ caller opt t).2).filterMap
        (fun u => if u.2.2.1.logsRun then some (.run u.1 u.2.1) else none)
theorem mount_runs_order (σ : Nat → Option Nat) :
    (flushL (mount σ caller opt t).2).1.Pairwise (fun a b => PostOrd a.pos b.pos)
theorem flush_once (effs : List (Eff K V)) : (flushL (flushL effs).2).1 = []
```

`flush_once` holds by the encoding: the modelled user effects read no signal and their run flag is never reset, so that an `onMount` callback runs once ([[ref:lifecycle.onmount.untracked]]) is a modelling assumption, not a theorem; the Untrack of its reads is not modelled.

The post-order comes from the algorithms, not from the definition of the flush: `inst_post` proves that the deferred effects of InstantiateComponent step 4.c are placed after those of the template, so that the tree order of the effects is the post-order of the instances. After any run, the effect tree has the shape that the instantiation with the current keys gives, whatever the history (`reach_shape`), and every user effect has run (`reach_ran`). In any reachable state, `unmount` removes the DOM first and then runs exactly the teardowns of the current instances (each `onDestroy` callback, each function returned by an `onMount` callback, each `$effect` teardown) once, in post-order ([[ref:lifecycle.ondestroy]], [[ref:lifecycle.onmount.cleanup]], [[ref:lifecycle.ondestroy.order]], [[ref:lifecycle.ondestroy.after-removal]], [[ref:component.unmount]]). Directly after `mount`, before the first flush, `unmount` removes the DOM and calls nothing (`unmount_before_flush`, [[ref:lifecycle.ondestroy]]):

```lean
theorem reach_shape {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    eraseL effs = (mount σ caller opt t).2
theorem unmount_spec {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    unmount effs = .removed [] :: (usersL (mount σ caller opt t).2).filterMap
      (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none)
theorem unmount_order {σ : Nat → Option Nat} {effs : List (Eff K V)} (h : Reach caller opt t σ effs) :
    ∃ tds, unmount effs = .removed [] :: tds ∧ tds.Pairwise (fun a b => PostOrd a.pos b.pos)
```

**Branch slots and dynamic components.** A step with the current keys creates, destroys and runs nothing (`step_same`, [[ref:component.dynamic.same]]); `slot_same` keeps the branch of a SameValueZero key; the callbacks that a step runs are in post-order (`step_runs_order`). When the key of a slot changes, the new branch is created first, in pre-order, then the DOM of the old branch is removed, then its teardowns run in post-order ([[ref:component.dynamic.switch]], [[ref:component.dynamic.nullish]], [[ref:render.callee-change]], [[ref:if.update.switch]], [[ref:component.instance.destroy]]):

```lean
theorem slot_switch (σ σ' : Nat → Option Nat) (s : Nat) (c : Path) (ch : List (Option (CMap K V)))
    (alts : List (Tmpl K V)) (a : Nat) (br : List (Eff K V))
    (hb : eraseL br = (instSel σ ch c (some a) 0 alts).2) (hr : ∀ u ∈ usersL br, u.2.2.2 = true)
    (ha : a < alts.length) (hne : σ' s ≠ some a) :
    ∃ tds, (updE σ' (.slot s c ch alts (some a) br)).1 =
        (instSel σ' ch c (σ' s) 0 alts).1 ++ .removed (c ++ [a]) :: tds ∧
      (instSel σ' ch c (σ' s) 0 alts).1.Pairwise (fun x y => PreOrd x.pos y.pos) ∧
      (∀ e ∈ (instSel σ' ch c (σ' s) 0 alts).1, ∃ a' p', σ' s = some a' ∧ e.pos.1 = c ++ a' :: p') ∧
      tds = (usersL (instSel σ ch c (some a) 0 alts).2).filterMap
        (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none) ∧
      tds.Pairwise (fun x y => PostOrd x.pos y.pos) ∧
      (∀ e ∈ tds, ∃ p', e.pos.1 = c ++ a :: p')
```

**Recursion without a bound** (`SvelteRender/ComponentsFuel.lean`, [[ref:component.recursive]]). `Le r₁ r₂` holds when `r₁` is `r₂` or a model error. Every construct of `render` is monotone for it, because no construct catches a model error (a boundary catches thrown values only), so `render` is monotone in its bound and a result that is not a model error does not depend on the bound:

```lean
theorem render_mono {n m : Nat} (h : n ≤ m) (sc : Scope V) (ns : List RNode) :
    Le (render P C n sc ns) (render P C m sc ns)
theorem render_stable {n : Nat} {sc : Scope V} {ns : List RNode} {r : R V (List (Tree V))}
    (h : render P C n sc ns = r) (hr : ∀ m, r ≠ .error (.model m)) :
    ∀ m, n ≤ m → render P C m sc ns = r
theorem render_unique {n m : Nat} {sc : Scope V} {ns : List RNode} {r₁ r₂ : R V (List (Tree V))}
    (h₁ : render P C n sc ns = r₁) (h₂ : render P C m sc ns = r₂)
    (hr₁ : ∀ e, r₁ ≠ .error (.model e)) (hr₂ : ∀ e, r₂ ≠ .error (.model e)) : r₁ = r₂
```

`RenderLim` (the result at some bound, when it is not a model error) is therefore a partial function of the program, with `renderLim_unique`, and `mount_view_stable` gives the same for the DOM of `mount`. A component that renders itself on data that decreases, such as a tree of any depth, has a bound for each data at which `render` succeeds (the depth of the data plus the nesting of its template), and the result does not change beyond it; the theorems need no upper limit on the depth, only that the recursion of the user's code terminates.

**The API** (`SvelteRender/ComponentsApi.lean`). `createContext` keys are distinct from each other (`createMany_nodup`, [[ref:context.create.key]]); that they differ from every value of user code (`created_ne_user`, [[ref:context.create]]) holds by the choice of the type of keys, which has a separate constructor for them, so it is a modelling assumption stated as a theorem. `ctxGet_set`, `ctxGet_set_other` and `ctxGet_missing` are [[ref:context.create.set]], [[ref:context.create.get]], [[ref:context.create.has]] and [[ref:context.create.missing]]. `outside_throws` restates [[ref:context.outside]] and [[ref:lifecycle.outside]] for a function `withContext` and holds by `rfl`; the instance tree never calls it, since its scripts run only during an initialization, so these two requirements are only tested. On the children of the target, `mount_appends` and `mount_anchor` are [[ref:component.mount.target]] and [[ref:component.mount.anchor]], `unmount_mount` is [[ref:component.unmount.no-residue]] (the target is left with exactly the nodes it had), `unmount_keeps_other` keeps the nodes of other roots ([[ref:component.unmount]]) and `unmount_twice` is [[ref:component.unmount.not-mounted]].

**Small models** (`SvelteRender/ComponentsMisc.lean`), each a transcription of its operation with the laws its requirements state; the laws follow from the definitions (`simp` or `rfl`), so they check the transcription, not deeper properties: `$bindable` props (`bound_write`, `bound_pass`, `unbound_write`, `unbound_parent_wins`, `unbound_fallback`, `bind_undefined`, `not_bindable_local`; [[ref:sec-bindable-rune-client]]); raw snippets (`raw_run`: one call of `render`, none when hydrating, one getter per argument, `setup` after the insertion or adoption and only when given, and the teardown once, last, exactly when `setup` returned one; [[ref:sec-renderrawsnippet]]; updates of the arguments are not inputs of the model, so [[ref:snippet.raw.not-reactive]] is a modelling assumption); debug tags (`debug_first`, `debug_rerun`, `debug_count`, `debug_equal_relog`: a log at the mount and one per flush in which a signal that the tag read changed, by the equality of the signal and not by the content of the snapshot, so that assigning a new object with an equal snapshot logs again; [[ref:sec-renderdebugtag]]); declaration tags (`decl_tdz`, `decl_order`; [[ref:sec-evaluatedeclarationtag]]); boundaries (`handle_order`, `handle_not_able`, `handle_transform_throws`, `handle_onerror_throws`, `handle_failed_falsy`, `handle_reset_sync`, `reset_creates`, `reset_twice`, `reset_destroyed`, `reset_after_onerror_throws`, `hydrate_failed`; [[ref:sec-boundaryhandleerrornow]], [[ref:sec-boundaryfail]], [[ref:sec-svelte-boundary-hydration]]); and the order of head content: `instHeads` lists the InstantiateHead calls of an instantiation (those of a component's `svelte:head` elements first, then those of the nodes of its template in document order) and `headAfter` appends the content of each after the nodes already in `document.head` (step 2 of [[ref:sec-instantiatehead]]); `head_after_mount` shows that after the instantiation of a component, `document.head` holds the nodes it had, then the component's own content, then that of the nodes of its template in document order (`hoist_comp`, `hoisted`; [[ref:svelte-head.hoisted]], [[ref:svelte-head.client.insert]], [[ref:svelte-head.client.order]]), and `lastTitle_append` that the title after a mount is that of the title element instantiated last ([[ref:svelte-head.title.client-several]]).

**The instances in the document** (`SvelteRender/ComponentsDom.lean`). `instPaths σ p t` lists the instances whose content is in the document for the keys `σ`, in document order. `instPaths_loc`: these are exactly the instances that the template has for the keys (`Loc`, so those whose scripts run); `instPaths_doc`: the list is in document order (an instance before the instances inside it, earlier nodes first, [[ref:component.instance.in-place]]); `reach_users_dom`: in every state of a run, every user effect of the effect tree belongs to one of these instances, so a destroyed branch leaves no effect behind ([[ref:component.instance.destroy]]). The executable writes `instPaths` after each phase, and the generated tests compare it with the marker elements in the document.

### Not proved {#sec-annex-d-render-components-not-proved}

- **Connection to the other models.** The instance tree is not connected to `render`, `mount` and `update`, nor to the effect tree of [[ref:sec-annex-d-lean]]: its effects are those of the clauses of chapter 15 only, and that `SvelteReactivity` schedules them as `flushL` does is not proved. The small models are not connected to `render` either.
- **The order of the block effects of one step.** That `updL` visits the slots of a step in tree order is the definition; with several slots whose keys change in one step, the generated tests compare the interleaving with the reference implementation (19 of the 156 steps of the tree tests remove two or more branches).
- **Modelling assumptions of the encoding.** Some requirements hold because of how the model encodes programs, not by a proof: [[ref:context.parent.render-tree]] and snippets passed as values (`Tmpl` has no snippets and no place where they are declared: the generator writes a snippet that a parent declares and a child renders as a slot of the child); [[ref:lifecycle.onmount.untracked]] (`flush_once`: the modelled user effects read no signal); [[ref:component.mount.effects-deferred]] (`inst_no_run`: scripts create user effects and never run them); [[ref:snippet.raw.not-reactive]] in this small model (updates are not its inputs; the proof is in [[ref:sec-annex-d-ssr-pkg-10-template-tags-10]]); [[ref:context.create]] (`created_ne_user`, by the type of keys); [[ref:context.mount-option]] in its clause that `setContext` does not modify the given Map (maps are immutable values in the model); [[ref:context.outside]] and [[ref:lifecycle.outside]] (`outside_throws`, by `rfl`). The generated tests check the first against the reference implementation (snippets declared by a parent component and rendered by a child), and the second and third only for callbacks that read no state.
- **Small models.** Their theorems follow closely from their definitions: they check the transcription of the operations (for example that `onerror` comes before the `failed` snippet with the same reset function), not deeper properties.
- **Recursion.** That a particular recursive program terminates is a property of the user's code; the theorems say that the semantics does not depend on the bound, not that a bound exists.

### The executable {#sec-annex-d-render-components-executable}

`svelte-model render-components` ([[ref:sec-annex-d-core-executable]]) reads a template (`tree`: `{"comp": {"script": [...], "body": [...]}}` or `{"slot": {"s": n, "alts": [...]}}`), the keys of the slots at the mount and at each later step (`steps`), the `context` option and the context maps of the caller (`caller`), and writes the events of each phase (the mount and its flush, each step, and `unmount`) and the instances whose content is in the document after each phase (`dom`, `instPaths`). With `"mode": "head"`, it reads a template of components with `svelte:head` content and writes the content of `document.head` after the mount (`headAfter [] (instHeads h)`) and the title.

### Generated tests {#sec-annex-d-render-components-tests}

`node tools/gen-lean-components-tests.js` (`--seed`, default 1; `--count`, default 60; `--check`) writes into `tests/suite/90-formal-render-components/`:

- **tree** (60 tests): a random tree of up to four levels of components whose scripts call `setContext`, `getContext`, `hasContext`, `getAllContexts`, `onMount` (with and without a returned function), `onDestroy`, `$effect` (with and without a teardown) and `$effect.pre`, with slots written as `#if` blocks, dynamic components (`<D />` with `D` a `$derived` component) and render tags of snippets, some of them declared by the parent component and passed as props ([[ref:context.parent.render-tree]]). `main.svelte` sets a context and renders the root in an `#if` block, or mounts it with `mount` from an `onMount` callback, without the `context` option, with `new Map([])` or with `new Map([['b', 5]])`; each step clicks a button that changes one to three keys, mostly of slots that are rendered and to a different key (the content of a branch mostly has a teardown), and the last one closes the `#if` block or calls `unmount`. The test compares the `console.log` calls of each phase with the model's, including, for each teardown, whether the marker element of its instance is still in the document (it never is, [[ref:lifecycle.ondestroy.after-removal]]), and, after each phase, the marker elements in the document, in document order, with `instPaths` ([[ref:component.instance.in-place]]). Of the 156 steps, 139 change the instances in the document, 19 remove two or more branches, and 17 change nothing observable (a key that is kept, or a slot that is not rendered). The state of the keys is a module `state.svelte.js`, which `main.svelte` resets, since the runs of a test in the client and hydrate modes share it.
- **head** (20 tests): nested components with `svelte:head` content placed before or after their child components; the test compares the `meta` elements of `document.head` and `document.title` with the model ([[ref:svelte-head.hoisted]], [[ref:svelte-head.client.order]], [[ref:svelte-head.title.client-several]]).

All 80 tests pass against the reference implementation in the client and hydrate modes.

### Simplifications {#sec-annex-d-render-components-simplifications}

- **Scripts** are lists of the statements above; JavaScript, props and template expressions are not modelled, keys are taken modulo SameValueZero, and the context functions are called during initialization only (calls from effects after the initialization, `set_context_after_init` and the legacy lifecycle functions are not modelled).
- **Effects.** Only the user effects of `onMount`, `onDestroy` and `$effect` (which read no signal) and the block effects of slots are in the effect tree; `$effect.pre` is a log at creation; render effects, nested effects, effects that read state and the effects of `{@attach}` and actions are not modelled. Slots have no transitions: a branch is destroyed at once (no outros, [[ref:sec-outros]]), and `unmount` has no `outro` option.
- **Slots** select a whole branch by a key; the props of dynamic components and the arguments of render tags are not modelled, nor `bind:this`.
- **mount and hydrate.** `hydrate` is not distinguished from `mount` (the adoption of server-rendered nodes is [[ref:sec-annex-d-ssr]]); the generated tests run in both modes. The `intro` and `events` options and the custom element and renderer variants are not modelled; the target is a list of nodes.
- **Deferred user effects.** Every top-level `$effect` and `onMount` of an instance script is deferred to step 4.c of InstantiateComponent (`inst` places the deferred effects after those of the template). This is how the reference implementation behaves (`user_effect` defers when the active effect is a branch effect, and `mount` creates one with `new Boundary`), and it is what step 3 of [[ref:sec-createusereffect]] says (the current effect is the one that was current when InstantiateComponent was called), as [[ref:lifecycle.onmount.order]] and [[ref:component.instance.effects-order]] need. An earlier version of that step required "the branch effect of a component instance", which InstantiateComponent and `mount` do not create, so read literally it never applied.
- **Snippets** are not modelled: a render tag of snippets is a slot of the component that renders it, wherever the snippets are declared (a modelling assumption for [[ref:context.parent.render-tree]]).
- **Small models.** `$bindable`: a bound prop holds the parent's value, ownership warnings and proxies are not modelled. Raw snippets: the HTML and its trimming are not modelled, and updates of the arguments are not inputs. Debug tags: whether a signal that the tag read changed in a flush is an input (`DFlush.changed`), not derived from state. Declaration tags: non-rune declarators only. Boundaries: one boundary record, its parent is not modelled (a propagated exception is an event), async mode and forks are not modelled. Head content: hydration of the head is not modelled.

## Render integration {#sec-annex-d-render-integration}

The files `SvelteRender/Integ*.lean` connect some of the models of chapters 10, 14, 15 and 16 that the sections above leave separate: the set of instances of [[ref:sec-annex-d-render-components]] with `render`, the teardowns of the instance tree with the dynamic effect tree model of `SvelteReactivity.Values.Tree`, snippets passed as values, the effect tree of element directives derived from the algorithms that create it, the context functions outside an initialization, dynamic components with props, outros and `bind:this`, attachments in spreads and on components, and the `style` attribute as a CSS declaration list. ECMAScript and CSS are parameters (an oracle `AttOracle` for ToBoolean, IsStrictlyEqual and callability; a tokenizer `tok` for CSS Syntax), never axioms. The theorems are listed in `SvelteRender/AxiomsInteg.lean` (118 theorems) and depend on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. The concrete evaluations `spec_intro_before_bindThis`, `resume_bind_this_null` and `render_tree_example` witness defects or examples and are not counted as proofs of requirements; `spread_same` is a lemma that unfolds step 2.b of ApplySpreadAttachments.

### The instance tree in `render` and in the effect tree {#sec-annex-d-render-integration-tree}

`SvelteRender/IntegRender.lean`. `tr` translates a template of the instance tree (`Tmpl`) into a node of `render` ([[ref:sec-instantiatefragment]]): a component element becomes a component node without props (InstantiateComponent, [[ref:sec-instantiatecomponent]]) whose template is a marker element of its path followed by the translation of its template, and a slot becomes a chain of `#if` blocks on the key of its state. The scripts and context maps of the instances are not translated. `render_marks` shows that, when the keys of `render`'s context are those of the instance tree (`KeysOK`), `render` succeeds and the markers of the resulting DOM are, in document order, the instances that `instPaths` lists; `render_loc` (with an injective marker) that an instance exists in the instance tree (`Loc`, so its script runs) exactly when its marker is in the DOM that `render` produces ([[ref:component.instance.in-place]]). So `render` and the instance tree agree on the set of instances and their order after a mount; the events of the instances (context reads, effects, teardowns) and updates are not connected to `render`.

```lean
theorem render_loc [DecidableEq K] (hk : KeysOK C keyJs σ) (t : Tmpl K W) (n : Nat) (sc : Scope V)
    (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) (hinj : ∀ a b, mark a = mark b → a = b)
    (c : Path) :
    (∃ A S, Loc σ [] t c A S) ↔
      ∃ ts, render P C n sc [tr nm keyJs [] t] = .ok ts ∧ mark c ∈ marksL ts
```

`toETL` maps the effects of the instance tree to the trees of `SvelteReactivity.Values.Tree` (the dynamic effect tree model of [[ref:sec-annex-d-lean-values-ext]], separate from the reactivity machine): each slot becomes a node without a teardown and each user effect a leaf. `tdL_destroy` and `unmount_destroy` show that the teardowns of the instance tree (`tdL`, `unmount`) are those of DestroyEffect of that model ([[ref:sec-destroyeffect]], [[ref:sec-destroyeffectchildren]]). Both recursions are children first, so this is a structural correspondence; the run order of the effects is not connected to `SvelteReactivity`.

### Snippets passed as values {#sec-annex-d-render-integration-snippets}

`SvelteRender/IntegTree.lean`. `X` extends the template with snippet props: a component element carries the snippets it passes (`comp script snips body`), and a render tag (`render i`) renders the snippet at position `i` of the closures in scope (`Clo`: the snippet's content with the snippets of the place where it was declared). `xev` instantiates such a template ([[ref:sec-renderrendertag]]): the content of a snippet is instantiated in the component context of the instance that renders it, which is the context in which `getContext` reads ([[ref:context.parent.render-tree]]). `xev_expand` shows that this equals the instance tree of the template in which each render tag is replaced by the content of its snippet (`expand`), and `xmount_read` transports `mount_read` of [[ref:sec-annex-d-render-components-theorems]] to templates with snippets passed as values:

```lean
theorem xev_expand (σ : Nat → Option Nat) : ∀ (n : Nat) (t : X K V)
    (chain : List (Option (CMap K V))) (env : List (Clo K V)) (p : Path),
    xev n σ chain env p t = (inst σ chain p (expand n env t)).1
```

### The effect tree of element directives {#sec-annex-d-render-integration-directives}

`SvelteRender/IntegDirectives.lean`. `inst` follows InstantiateRegularElement steps 5 to 7 ([[ref:sec-instantiateregularelement]]), CreateDynamicElement ([[ref:sec-createdynamicelement]]) and InstantiateComponent, and every effect is appended by CreateEffect ([[ref:sec-createeffect]]) with the kind and children that ApplyAction, ApplyAttachment, BindThis and MaybeScheduleIntro give it ([[ref:sec-applyaction]], [[ref:sec-applyattachment]], [[ref:sec-bindthis]], [[ref:sec-maybescheduleintro]]); `EN.runsL` is the order of the user effects in tree order ([[ref:sec-traverseeffecttree]]) and `EN.tdsL` that of the teardowns of DestroyEffect. Step 5 did not say in which order `bind:this` and transition directives are applied among the directives; two placements are modelled: `spec`, that earlier text read with the directives of step 5 in source order, and `ref`, the reference implementation, where `bind:this` is applied after the content with the actions and attachments, in source order, and the intros of a fragment are created after all its elements. `ref` was read from the reference implementation. The algorithm now applies `bind:this` in step 7 with the actions and attachments, in source order, as `ref` does, and the transition directives in step 8; that the reference creates the intros of a fragment after all its elements is within the order that Annex E leaves implementation-defined ([[ref:sec-annex-e-transitions]]), so `ref` is one admissible order of the corrected algorithm.

- `inst_runs`: for templates without `bind:this` and transitions, the order of the runs equals `ETree.pre` of the effect tree of [[ref:sec-annex-d-render-bindings-events-directives]], which was defined from the prose of [[ref:sec-element-directive-application-order]]; so that definition is now derived ([[ref:use.order.element]], [[ref:use.order.tree]], [[ref:use.order.effects]], [[ref:use.order.svelte-element]]).
- `destroy_order_derived`: in both placements, the teardowns run in the order in which the effects ran ([[ref:use.order.destroy]]).
- `listen_before_dirs`: for an element anywhere in a mounted template, the listener of an event attribute is added by the instantiation and its actions and attachments run in the flush that follows ([[ref:event.attach.before-actions]]); `pre_before_dirs`: the `$effect.pre` callbacks of a component run during the instantiation, before the actions and attachments of its template ([[ref:use.order.effects]]). The order of the two phases is that of `mount` followed by the flush (`mountTrace`).
- `ref_bindThis_before_intro`: with `ref`, the `bind:this` of an element runs before its intro, and all intros come last ([[ref:transition.params.bind-this]]). `spec_intro_before_bindThis` shows that with `spec`, `<div in:t bind:this={x}>` calls the transition before the assignment, which contradicted that requirement and led to the correction of step 5. `bindThis_placement` states where `bind:this` is in each placement.
- `listener_requirements_conflict`: no order of the listeners of one element satisfies both the earlier text of [[ref:bind.runtime.handler-order-direct]] (the listener of the event attribute is added first) and [[ref:event.attach.after-bindings]] for a non-delegated event type with a binding listener and an event attribute. The requirement now agrees with [[ref:event.attach.after-bindings]], and the order of the reference implementation is the defect [[ref:sec-annex-f-attach-order]].

### Context and lifecycle functions outside an initialization, wrappers and dynamic components {#sec-annex-d-render-integration-life}

`SvelteRender/IntegLife.lean`, part 1. The agent state `CS` has the component context records with their [[Contexts]] and [[Parent]] ([[ref:sec-component-context-record]]) and CurrentComponentContext ([[ref:sec-currentcomponentcontext]]); `getMap` is GetContextMap ([[ref:sec-getcontextmap]]) and `callOn` applies `getContext`, `hasContext`, `getAllContexts` or `setContext` to a map ([[ref:sec-context-functions]]). `mountW` is `mount` with the `context` option, called while no component context is current, of a function that calls `setContext` and then the component ([[ref:sec-mount]], [[ref:component.function.wrapper]]); the script of the instance calls context functions during its initialization, in top-level `$effect`s, which `flushEffs` runs with the context that was current when they were created, and in event handlers, which `dispatchAll` runs after `mount` has returned.

- `mount_flush_log`: the results of the calls made during the initialization and then by the effects are those of the calls applied in that order to one map, the entries of the option with the wrapper's entries set on them ([[ref:context.in-reaction]], [[ref:context.mount-option]], [[ref:component.function.wrapper]], [[ref:context.set.returns]]); `get_after_set`: on such a sequence, `getContext(k)` returns the value of the last `setContext(k, v)` before it ([[ref:context.set.own-component]]).
- `handlers_throw`: every call of the four functions by an event handler throws `lifecycle_outside_component`, in the order of the handlers, and no map changes ([[ref:context.outside]], [[ref:lifecycle.outside]]).

Part 2. `update` is UpdateBranchSlot ([[ref:sec-updatebranchslot]]) for a dynamic component element ([[ref:sec-instantiatecomponentelement]]) with `bind:this`: a new branch creates an instance with the current props (`DS.props`, [[ref:component.dynamic.switch]]) and a BindThis effect; `destroyBr` removes the DOM, runs `onDestroy` and then the teardown of BindThis. `bind_this_no_outro`: without outros, after every step `bind:this` holds the instance of the only branch, or null when there is none ([[ref:component.bind.this.dynamic]], [[ref:bind.this.component]]); `outro_keeps`: with outros, a switch keeps the old branch (outroing) beside the new one; `finish_order`: when the outro ends, the DOM is removed before `onDestroy` ([[ref:lifecycle.ondestroy.after-removal]]); `resume_bind_this_null`: the algorithms give null for `bind:this` when a branch is resumed while the other branch's outro ends, which [[ref:component.bind.this.dynamic]] did not allow; [[ref:component.bind.this.dynamic-resume]] now states it (test `15-components/bind-this-dynamic-resume`). The teardown of BindThis after the outros of a branch reads the current bound value (`destroyBr`, [[ref:bind.this.destroy]]). `bind_this_outro`: with outros, for every run in which no outroing branch is selected again, with any number of outroing branches that end in any order, `bind:this` holds the instance of the branch that is not outroing; when there is none, it holds null or the instance of a branch that is still outroing. `finish_keeps_bound`: the end of the outros of another instance assigns nothing. The teardown view of [[ref:transition.outro.teardown-view]], which svelte 5.59.2 applies to that read, is not modelled ([[ref:sec-annex-f-bind-this-outro]]).

### Attachments in spreads and on components {#sec-annex-d-render-integration-attach}

`SvelteRender/IntegAttach.lean`. `spreadAtt` is ApplySpreadAttachments ([[ref:sec-applyspreadattachments]]) followed by the flush: the cleanups run as DestroyEffect runs, the calls when the new `user` effects run; the mapping `effects` keeps the place of a key once it has an entry, as the properties of an ECMAScript object do, and step 1 does not remove entries. Step 1 did not state its order; it now visits the entries in the order in which they were first added, as the model and the reference implementation do. A cleanup runs only for a value that was called (truthy) and returned a function. `compProps` is the props object of an instance with one attachment key per attach tag ([[ref:attach.component.prop]]).

- `component_attach_first`: the first spread calls the truthy values of the attach tags with the element, in the order of the tags, and applies no String-keyed prop ([[ref:attach.component.spread]], [[ref:attach.key]]).
- `spread_stable`: when the merged object is recomputed with the same values under its attachment keys (other properties may change), ApplySpreadAttachments cleans nothing up and calls nothing, provided IsStrictlyEqual is reflexive on truthy values ([[ref:attach.key.update]]); `component_attach_stable`: when the props of a component change any number of times while its attach tags keep their values, only the first spread calls the attachments ([[ref:attach.component.stable]]). That the props object keeps the same values when no signal read by the attachment expression changes is the premise, not modelled.

### The `style` attribute {#sec-annex-d-render-integration-style}

`SvelteRender/IntegStyle.lean`. `styleDecls tok` is StyleDeclarations ([[ref:sec-styledeclarations]]) over the tokens of a CSS tokenizer `tok` (a parameter): `splitTop` splits at the semicolons outside blocks, as consuming a list of declarations does (CSS Syntax §5.4.5), and `declOf` takes a name, a colon and a value with its `!important` flag. `splitTop_semicolon` shows that a semicolon inside balanced blocks never ends a declaration; `styleDecls_reserved` that no declaration of the attribute survives for a property that a directive names ([[ref:style.precedence]], [[ref:style.set]]). The executable uses the tokenizer `CssTok.tok` (strings with escapes, comments, `url(`, idents). `styleDecls` is a separate model: `render` and the SSR model still compute the inline style with `styleState`, which splits the attribute at every `;` (`SvelteRender/Attrs.lean`); `#guard` checks that for `--x: [a;b]; color: blue` with `style:color`, `styleDecls` keeps `--x` with the value `[a;b]` and `styleState` gives it `[a`.

### Not proved {#sec-annex-d-render-integration-not-proved}

- The `ref` placement is read from the reference implementation (compiled output and runs); it agrees with the corrected steps 5 to 8 of [[ref:sec-instantiateregularelement]] for `bind:this`, and its order of the intros is one that Annex E allows, but no theorem derives it from the new text. The generated tests check only what both placements agree on, and [[ref:transition.params.bind-this]].
- That `SvelteRender`'s user effects run as `EN.runsL` lists them is the tree order of [[ref:sec-traverseeffecttree]], not a proof about the reactivity machine; the teardowns are connected to the dynamic effect tree model only.
- `render` is connected to the set of instances after a mount, not to their events or to updates; `render` does not use `styleDecls`.
- Not covered: the deep read of action parameters; updates of the arguments of raw snippets and their HTML; rune declarators of declaration tags; `@html` content that is not plain text; the head order, the title and the boundary functions in `render`; the DOM of render tags whose callee is neither an identifier nor a conditional expression of identifiers (only the instances they create, through `xev`). `svelte:options` at run time (`namespace`, `preserveWhitespace`) and conditional callees are in the lowering of [[ref:sec-annex-d-render-unify]].

### The executable {#sec-annex-d-render-integration-executable}

`svelte-model render-integration` ([[ref:sec-annex-d-core-executable]], `SvelteRender/IntegCommand.lean`) reads one JSON object whose `family` is `intro` (a template; the synchronous events, the runs for both placements and the teardowns), `context` (the `context` option, the wrapper's entries and a script; the result of each call), `snippet` (a template with snippets passed as values; the events of `xmount`), `dynamic` (keys, props and the end of outros; the events, `bind:this` and the branches after each step), `attach` (successive merged objects; the cleanups and calls of each ApplySpreadAttachments) or `style` (a base and directives; the declarations).

### Generated tests {#sec-annex-d-render-integration-tests}

`node tools/gen-lean-render-integration-tests.js` (`--seed`, default 1; `--count`, default 10) writes 60 tests into `tests/suite/90-formal-render-integration/`, client mode only. Each test cites only the requirements that its content exercises (for example [[ref:context.parent.render-tree]] only when reading the context of the component that declares a snippet would give another log).

- **intro** (10): a random template in an `#if` block with `use:`, attach tags, `in:` transitions, `bind:this`, event attributes, `svelte:element` and child components with `$effect.pre` and `$effect`; the order of the calls and of the teardowns, that an event dispatched by an action or attachment during its setup reaches the event attribute of its element, and that every transition function sees its element bound. All pass.
- **context** (10): an event handler mounts, with or without the `context` option, a function that calls `setContext` and then a component whose script calls `getContext`, `hasContext`, `getAllContexts` and `setContext` during its initialization, in `$effect`s and in event handlers; the component that calls `mount` sets an entry that must not be visible ([[ref:component.mount.context-parent]]). All pass.
- **snippet** (10): components declared in snippets that are passed as props to other components and rendered there, with context reads. All pass.
- **dynamic** (10): a dynamic component element with `bind:this` switched between three components and null, half with outros; every switch is followed by the end of the outros, so no branch is resumed. After every step the test compares the bound value with that of the model. The tests `dynamic-001`, `-003`, `-005`, `-007` and `-009`, which have outros, fail against svelte 5.59.2, which assigns null when the outros of the replaced instance end ([[ref:sec-annex-f-bind-this-outro]]); they pass on a copy whose BindThis teardown reads the current value.
- **attach** (10): attach tags with constant values on a component that spreads its props, and the attachment keys of an object spread onto an element whose values change (each step changes at least one), become falsy or disappear. All pass.
- **style** (10): a `style` attribute with semicolons in blocks and strings, escapes and comments, with `style:` directives; only properties with plain values are read. Five fail and are expected failures: the reference splits the attribute at semicolons inside `{}` and `[]` blocks and inside strings with escaped quotes, and loses the declarations that follow ([[ref:sec-annex-f-style-split]]).

### Simplifications {#sec-annex-d-render-integration-simplifications}

- Effects have no reads: a template's effects run once at the mount; render effects have no run of their own; event listeners are synchronous events, not dispatch. Bindings other than `bind:this` and outro transitions (`out:`) are not in the effect tree of directives.
- MaybeScheduleIntro: steps 1 and 2 (whether intros are enabled, [[ref:sec-transition-intro-option]], and whether the block is being created for the first time) are not modelled; every `in:` and `transition:` directive creates an intro effect, of kind `user` (step 3 says only "an effect").
- Dynamic components: the props are one integer shared by all instances; every branch has the same outro, which ends when the test says so; `bind:this` is the only binding.
- Context: keys are a type with equality, values a type `V`; one instance is mounted below the root context (nested instances are in [[ref:sec-annex-d-render-components]], during the initialization only); the wrapper is the code that runs in the root context before the component is instantiated; `mount` is called while no component context is current; async mode (`set_context_after_init`), deriveds and calls after an `await` are not modelled; `hasContext` is true when the key has a value (values are never undefined).
- Snippets: render tags have no arguments; the executable has no branch slots in `snippet` templates.
- Attachments: values are `Option Nat` in the executable (`none` is a falsy value, `some n` a function that returns a cleanup); the stored value of an attach tag whose expression depends on state is implementation-defined (Annex E), so the tests use constant values on components.
- Style: the tokenizer of the executable covers strings, escapes, comments, `url(`, blocks and idents; numbers, units and other tokens are kept as text; `!important` is recognized with spaces and in any case.

## Bindings and events, extended {#sec-annex-d-render-bindings-events-ext}

Six files of `SvelteRender` model what [[ref:sec-annex-d-render-bindings-events-simplifications]] leaves out for chapters 02, 11, 12 and 16, on top of the machines of [[ref:sec-annex-d-render-bindings-events]]: `stopImmediatePropagation()`, exceptions and `currentTarget` in the dispatch, the delegated handlers that a dispatch without `stopPropagation()` runs on every path, the events and timing of the bindings, form reset, `bind:group` in hydration, the server output of the rendered bindings and its agreement with the client, white space processing, namespaces, spread attributes and spread event handlers. Like the models they extend, they are separate models: they do not change `render`, `mount` or `update`, and the models of white space and namespaces are not those that `render` uses ([[ref:sec-annex-d-render-bindings-events-ext-not-proved]]). JavaScript, the DOM, ECMAScript and CSS are not formalized: values are a parameter `V` and what the definitions need of them are oracle structures (`BOracle` with its laws `BLaws`, `NOracle`, `FOracle`, `IOracle`, `SOracle`, `SFacts`), whose laws are hypotheses of the theorems, never axioms. The theorems use only `propext`, `Classical.choice` and `Quot.sound` (`SvelteRender/AxiomsBindEventsExt.lean`, 190 theorems).

| File | Content |
|---|---|
| `SvelteRender/BindEventsExtDispatch.lean` | `xDispatch`: `domDispatch` with `stopImmediatePropagation()`, exceptions (reported by a listener or rethrown in a microtask, steps 13 and 15 of DispatchDelegated) and `event.currentTarget` (steps 11 and 14); `pdispatch`, `domDispatch` without the branches of the stop propagation flag |
| `SvelteRender/BindEventsExtPlan.lean` | `dplan`: the delegated handlers that the requirements call for in a dispatch without `stopPropagation()`, and its agreement with `domDispatch` |
| `SvelteRender/BindEventsExtBindings.lean` | read-only bindings with their event tables (`ROBind`, `roRun`, `roEvents`), `buffered`, dimension bindings, `currentTime`, `paused`, `muted`, `volume`, `playbackRate`, the scroll bindings of `svelte:window`, `bind:files`, `select multiple`, the checkbox group member of step 5.b of BindGroup (`memberEffectX`), setup assignments (`setupA`), the resynchronisation after a tick (`stepT`), the deferral while focused, form reset (`resetRun`) and `bind:group` in hydration (`hydrateGroup`) |
| `SvelteRender/BindEventsExtServer.lean` | `serverBinding`, the contribution of a binding to the server output, and its agreement with the client |
| `SvelteRender/BindEventsExtMarkup.lean` | CleanFragmentNodes (`clean`), InferFragmentNamespace, ChildNamespace and ElementNamespace (`inferNs`, `childNs`, `elementNs`), steps 1 to 3 and the per-key action of step 6 of ApplySpreadAttributes (`merge`, `withRemoved`, `spreadAction`) and ApplySpreadEventHandler for types that are not delegated (`sehStep`) |
| `SvelteRender/BindEventsExtCommand.lean` | the subcommand `bind-events-ext` ([[ref:sec-annex-d-render-bindings-events-ext-executable]]) |
| `SvelteRender/AxiomsBindEventsExt.lean` | the axiom audit of the theorems of the six files |
| `tools/lean-render-bindings-events-ext-run.lean` | the front end of the executable used when `svelte-model` is older than the model files |
| `tools/gen-lean-render-bindings-events-ext-tests.js` | the test generator ([[ref:sec-annex-d-render-bindings-events-ext-tests]]) |
| `tests/suite/90-formal-render-bindings-events-ext/` | its generated tests |

### Dispatch {#sec-annex-d-render-bindings-events-ext-dispatch}

`XEnv` adds to the environment of `domDispatch` the handlers that call `stopImmediatePropagation()` (`imm`, which also sets the stop propagation flag, so `XEnv.stopsOf h = E.stops h || imm h`) and the handlers that throw (`throws`). A native or managed handler's exception is reported and the dispatch goes on ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)); a delegated handler's exception is collected, the walk goes on, the first one is thrown by the listener that ran DispatchDelegated and the others are rethrown in microtasks (steps 13 and 15 of [[ref:sec-dispatchdelegated]]); a managed listener whose DispatchDelegated throws does not call its handler (the `?` of step 1.a of [[ref:sec-addmanagedlistener]]). `xDispatch` is a refinement of `domDispatch`:

```lean
theorem xDispatch_refines (X : XEnv V) (hR : Refines X) (bubbles : Bool) :
    (xDispatch X bubbles).base = domDispatch X.E bubbles

theorem imm_last (X : XEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (xDispatch X bubbles).base.log = A ++ c :: B) (hc : X.imm c.h = true)
    (hA : ∀ d ∈ A, X.stopsOf d.h = false) : B = []

theorem errors_reported (X : XEnv V) (bubbles : Bool) :
    ((xDispatch X bubbles).errs ++ (xDispatch X bubbles).micro).Perm
      (thrown X (xDispatch X bubbles).base.log)

theorem ddel_errors (X : XEnv V) (b : Nat) (st : XSt V) (hp : st.pend = []) :
    ∃ new, (xddel X b st).1.base.log = st.base.log ++ new ∧
      (xddel X b st).1.errs = st.errs ++ (thrown X new).take 1 ∧
      (xddel X b st).1.micro = st.micro ++ (thrown X new).drop 1 ∧
      (xddel X b st).2 = !(thrown X new).isEmpty

theorem current_target (X : XEnv V) (bubbles : Bool) :
    (xDispatch X bubbles).cts = (xDispatch X bubbles).base.log.map (·.node) ∧
      (xDispatch X bubbles).ct = none
```

`Refines X` holds when no handler calls `stopImmediatePropagation()` and either no handler throws or the path has no bubble-phase managed listener of the type: then the calls are exactly those of `domDispatch`. After the first handler that stops immediate propagation, nothing runs, neither the other listeners of its node nor the delegated handlers that the same walk would reach ([[ref:event.delegate.stop]]). Every exception is reported exactly once, by the host for a listener or by a microtask, and for each run of DispatchDelegated the first value its handlers throw is thrown from its listener (the run reports that it threw) and every further one in its own microtask, in the order of the calls ([[ref:event.delegate.errors]], `ddel_errors`). `event.currentTarget` is, in every handler, the node of the call (the element of a delegated handler, [[ref:event.delegate.current-target]]; the node of the listener otherwise) and is restored after the dispatch.

Without `stopPropagation()`, `SvelteRender/BindEventsExtPlan.lean` states which delegated handlers run in the terms of the requirements, independently of the steps of DispatchDelegated. A node `walker` has a delegation listener or a bubble-phase managed listener of the type; `bnd E i` is the nearest such node outside the node `i`; `walkedBy E i` is `bnd E i` unless it is the global document or object and a node outside the target and at most `i` is a walker (step 7.b of [[ref:sec-dispatchdelegated]]); `dplan E` lists, for each node of the path from the target outwards, its delegated handler run by `walkedBy`, except for a disabled element other than the target (`dcall`). `nostop_eq_plan`, which removes the stop branches of `domDispatch` (`pdispatch`), only restates the definitions; the theorems are:

```lean
theorem nostop_delegs (E : DEnv V) (hs : ∀ h, E.stops h = false) :
    delegs (domDispatch E true).log = dplan E

theorem nostop_all_delegated (E : DEnv V) (hs : ∀ h, E.stops h = false)
    (hr : ∀ i (hi : i < E.path.length), (E.path[i].deleg E.type).isSome = true →
      walkedBy E i ≠ none ∧ (i = 0 ∨ E.path[i].disabled = false)) :
    (delegs (domDispatch E true).log).map (·.h) = E.path.filterMap (·.deleg E.type)

theorem nostop_managed_boundary (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool)
    (A B : List (Call V)) (c : Call V) (h : (domDispatch E bubbles).log = A ++ c :: B)
    (hc : c.kind = .managed) (hcap : c.capture = false) :
    (∀ d ∈ A, d.kind = .delegated → d.at_ ≤ c.node) ∧
      (∀ d ∈ B, d.kind = .delegated → c.node < d.at_)
```

They hold on every path: any number of delegation roots (the mount target, `body` as a mount target, nested applications, `document`), native and managed listeners of either phase on any node (including the listeners of `svelte:window`, `svelte:document` and `svelte:body`), `disabled` elements and the global nodes. The delegated handlers that a bubbling dispatch runs are exactly `dplan`: each at most once, in path order, run by the nearest boundary outside it ([[ref:event.delegate.path-order]], [[ref:event.delegate.nested-roots]], [[ref:event.delegate.disabled]]). When every delegated handler of the path is reached, they all run once in path order, which is what `dispatch` of [[ref:sec-annex-d-render-events]] runs along the path without `stopPropagation()` (`dispatch_all`). The delegated handlers that run before a bubble-phase managed listener of a node N are run by boundaries at N or inside it, so (with `bnd_le`) every delegated handler of the nodes between the target and N runs before the listener's handler, and those that run after it are run by boundaries outside N ([[ref:event.delegate.managed-boundary]], [[ref:event.delegate.same-node]]).

### Bindings {#sec-annex-d-render-bindings-events-ext-bindings}

A read-only binding `ROBind` has the events after which it reads the element, a conversion, whether it assigns at setup, and whether its destruction removes its listeners: the bindings set up with BindProperty ([[ref:sec-bindproperty]], `naturalWidth`, `naturalHeight`, `videoWidth`, `videoHeight`, `duration`) add listeners that nothing removes (step 2 of BindProperty), the others remove theirs. `roEvents` transcribes the event tables of [[ref:sec-bind-media-read-only]], [[ref:bind.natural-size]], [[ref:bind.focused]], the size bindings and `online` of `svelte:window` and the bindings of `svelte:document`; it is a definition that no theorem constrains, checked only by the generated tests. A run has host changes of the property with or without an event, assignments of the bound value and the destruction.

```lean
theorem ro_sets {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (steps : List (ROStep P V)) :
    (roRun B p0 v0 steps).sets = (if B.initial then [B.conv p0] else []) ++ roFired B true steps

theorem ro_not_written {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) (steps : List (ROStep P V)) :
    (roRun B p0 v0 steps).prop = lastProp p0 steps

theorem ro_destroy {P : Type} (B : ROBind P V) (hr : B.removes = true) (alive : Bool)
    (ss : List (ROStep P V)) : roFired B alive (.destroy :: ss) = []

theorem ro_refines_rstep {P : Type} (B : ROBind P P) (hc : ∀ p, B.conv p = p) (hi : B.initial = true)
    (p0 v0 : P) (steps : List (ROStep P P)) (hd : ∀ s ∈ steps, s ≠ .destroy) :
    ((roRun B p0 v0 steps).bound, (roRun B p0 v0 steps).prop) =
      (steps.filterMap (toRStep B)).foldl rstep (p0, p0)
```

For every read-only binding, it assigns at setup and after each of its events and at no other time ([[ref:bind.readonly.initial]], [[ref:bind.media.event-table]], [[ref:bind.property.readonly]]), never writes the element ([[ref:bind.readonly.not-written]]), stops at its destruction when it removes its listeners ([[ref:svelte-window.bind.teardown]], [[ref:svelte-document.bind.teardown]]), and refines the abstract `rstep` of [[ref:sec-annex-d-render-bindings-events-twoway]]. `ro_destroy_kept` restates that the bindings of BindProperty go on after the destruction; no requirement says whether a media binding assigns after its element is destroyed, so the tests do not observe it. `buffered_no_repeat` ([[ref:bind.media.time-ranges]]), `rect_none_before_report` and `size_reads_element` ([[ref:bind.dimensions.resize-observer]], [[ref:bind.dimensions.element-size]]) state the time ranges and dimension bindings.

```lean
theorem ct_agree {N : Type} (O : NOracle V N) (hN : ∀ n, O.toNum (O.ofNum n) = some n)
    (hR : ∀ n, O.eqN n n = true) (hS : ∀ a b, O.eqN a b = O.eqN b a)
    (hT : ∀ a b c, O.eqN a b = true → O.eqN b c = true → O.eqN a c = true)
    (st : CtSt V N) (h : CtInv O st) :
    (∀ t, (ctStep O st (.time t)).writes = st.writes) ∧
      (∀ v n, O.toNum v = some n → O.eqN (ctStep O st (.assign v)).time n = true)

theorem muted_agree (O : BOracle V) (L : BLaws O)
    (hE : ∀ a b, O.strictEq a b = true → O.toBool a = O.toBool b) (v : V) (m : Bool)
    (steps : List (MutedStep V)) :
    O.toBool (steps.foldl (mutedStep O) (mutedSetup O v m)).bound =
      (steps.foldl (mutedStep O) (mutedSetup O v m)).muted ∧
    (O.nullish v = true → (mutedSetup O v m).muted = m)

theorem scroll_write_quiet {N : Type} [DecidableEq N] (busy : Nat) (hb : busy ≤ 500) (pos : N) (t0 : Nat)
    (steps : List (ScrollStep N)) :
    let st := steps.foldl (scrollStep busy) (scrollSetup busy pos t0)
    (scrollSetup busy pos t0 : ScrollSt N).scrolls = [] ∧
    (∀ t, (scrollStep busy st (.assign none t)).scrolls = st.scrolls) ∧
    (∀ t, scrollStep busy st (.assign st.bound t) = st) ∧
    (∀ n t, some n ≠ st.bound → st.lastAct + 500 ≤ t →
      (scrollStep busy st (.assign (some n) t)).scrolls = st.scrolls ++ [n])
```

`currentTime` compares numbers with `eqN`, IsStrictlyEqual of Numbers (so -0 after 0 is not written): from every state of its invariant (kept by every step, `ctStep_inv`), a `timeupdate` or an animation frame writes nothing, and after an assignment of a number the property is IsStrictlyEqual to it ([[ref:bind.media.current-time]]). `muted_agree` ([[ref:bind.media.muted]]), `paused_agree` ([[ref:bind.media.paused]], with a rejected `play()`), `volume_setup_agree` and `rate_setup_agree` ([[ref:bind.media.volume]], [[ref:bind.media.playback-rate]]) state that the bound value and the property agree. `scroll_write_quiet` states [[ref:svelte-window.bind.scroll-write]] and [[ref:svelte-window.bind.scroll-initial]] for every implementation whose busy period is at most 500 ms: no scroll at setup, none for a nullish value, none for an assignment that does not change the bound value, and a scroll for a change to a number 500 ms after the last activity. `files_laws` ([[ref:bind.files]]) and `selectMultiple_laws` ([[ref:bind.select.multiple]], [[ref:bind.select.multiple-nullish]], [[ref:bind.select.multiple-invalid]]) give the `TwoWay` laws of `bind:files` and `select multiple`. `memberEffectX` is step 5.b of [[ref:sec-bindgroup]] for one checkbox: a falsy bound value counts as an empty Array, otherwise Invoke(value, `"includes"`); `memberEffectX_ok` connects it to `checkboxGroup`, and `group_throws` restates that an exception of `includes` aborts the effect.

```lean
theorem setupA_keeps {S E : Type} (B : TwoWay V E) (A : Accessors S V) (rule : V → E → Bool)
    (hN : B.NoEcho) (hPG : ∀ v s, A.get (A.set v s) = v) (s : S) (e : E) (hr : rule (A.get s) e = true) :
    A.get (setupA B A rule s e).1 = B.read e ∧ (setupA B A rule s e).2 = e

theorem resync_needed {S : Type} (O : BOracle V) (L : BLaws O) (A : Accessors S V)
    (changed : V → V → Bool) (hc : ∀ v, changed v v = false) (st : TSt (V := V) S String) (e' g : String)
    (hrej : ∀ v, A.set v st.s = st.s) (hg : A.get st.s = O.str g) (hne : g ≠ e') :
    (stepT O (textValue O) A changed st (.user e')).e = e' ∧
      (stepT O (textValue O) A changed (stepT O (textValue O) A changed st (.user e')) .tick).e = g

theorem focused_keeps_typed (O : BOracle V) (st : FSt) (hf : st.focused = true) (ss : List (FStep V))
    (ht : TypingOnly st.started ss) : (ss.foldl (fStep O) st).el = lastTyped st.el ss

theorem reset_sync (O : BOracle V) (L : BLaws O) (dv : String) (dc : Bool) (gv : List V) (e : String)
    (c : Bool) (cs : List Bool) :
    (textValue O).effect (resetValue O (.value dv false)) e = dv ∧
      (checked O).effect (resetValue O (.checked dc)) c = dc ∧
      (checkboxGroup O gv).effect (resetValue O .checkbox) cs = gv.map (fun _ => false)

theorem hydrate_group_user_input (O : BOracle V) (L : BLaws O) (gv : List V) (undef v : V)
    (hd : ∀ i j (hi : i < gv.length) (hj : j < gv.length), O.sameValueZero gv[i] gv[j] = true → i = j)
    (toggled : List Bool) (hl : toggled.length = gv.length) (ht : toggled.any id = true) :
    let dom := ((gv.map (ssrGroupChecked O true v)).zip toggled).map (fun p => p.1 != p.2)
    hydrateGroup O true gv undef v toggled = ((checkboxGroup O gv).read dom, dom)
```

The assignments at setup keep the element ([[ref:bind.value.default-value]], [[ref:bind.checked.nullish]], [[ref:bind.select.multiple-initial-undefined]]; `setupA_sync`: the bindings stay synchronized after them). A function binding whose setter rejects the typed value leaves the input showing it until the tick, after which the resynchronisation shows the getter's value ([[ref:bind.value.resync]]; `resync_tick`: whatever the setter does). While the input is focused, the binding effects of the batches that started while the user typed do not overwrite the typed value ([[ref:bind.value.focused-deferred]]); `focused_programmatic` restates that other batches write it ([[ref:bind.value.focused-programmatic]]). A write by other code after the assignment of the listener takes the batch out of these (`FStep.write`), so its commit writes the input, whatever is typed and committed in other batches (`focused_merged`; svelte 5.59.2 keeps the typed text, [[ref:sec-annex-f-focused-merged]]). After a form reset the controls show their defaults ([[ref:bind.value.form-reset]], [[ref:bind.checked.form-reset]], [[ref:bind.group.form-reset]]); `reset_canceled` restates `resetRun` for a canceled reset, and `reset_any_listener` states that a reset is canceled exactly when some listener prevented the default action, whichever is called last ([[ref:bind.form-reset.canceled]], [[ref:sec-annex-f-native-reset-cancel]]). Hydrating a group without user changes is a mount (`hydrate_group_eq_mount`); after user changes of a checkbox group, every member keeps what the user did and the bound value is the Array that a `change` event would assign ([[ref:bind.hydrate.group]]). For a radio group, the assignment of [[ref:bind.hydrate.group]] runs the binding effects again only if the derived value is not IsStrictlyEqual to the old one ([[ref:state.equality.strict]]); `hydrate_group_radio_same` restates that the members then keep the checked properties of the setup, which can leave two members checked.

### Server output of bindings {#sec-annex-d-render-bindings-events-ext-server}

`serverBinding O isUndef name sv el` is the contribution of a binding to the server output ([[ref:sec-bind-server-rendering]]): attributes, the content that replaces the children (escaped or not) and the selected options; only an undefined server value of a `select` takes its `defaultValue` (`isUndef`, [[ref:bind.server.select]]). `server_omitted` restates [[ref:bind.server.omitted]]; `server_spread_precedence` states [[ref:bind.server.spread]]. The agreement theorems compare what the HTML parser makes of the server output with the client's binding effects and setup assignments of [[ref:sec-annex-d-render-bindings-events]] and of this clause, so that hydration changes nothing:

```lean
theorem server_group_agrees (O : BOracle V) (U : V → Bool) (IO : IOracle V) (sv g : V) (el : SEl V)
    (c : Bool) (hv : el.valueAttr = some g) (hc : el.staticType = some "checkbox")
    (hnf : O.nullish sv = true → O.toBool sv = false) (hfn : O.toBool sv = false → O.nullish sv = true)
    (hI : O.toBool sv = true → IO.invoke sv g = .ok (O.includes sv g)) :
    memberEffectX O IO sv g c = .ok (parsedChecked (serverBinding O U "group" sv el))

theorem server_group_falsy_differs (O : BOracle V) (U : V → Bool) (IO : IOracle V) (sv g : V)
    (el : SEl V) (c : Bool) (hv : el.valueAttr = some g) (hc : el.staticType = some "checkbox")
    (hf : O.toBool sv = false) (hnn : O.nullish sv = false) (hinc : O.includes sv g = true) :
    memberEffectX O IO sv g c = .ok false ∧ parsedChecked (serverBinding O U "group" sv el) = true

theorem server_checked_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (el : SEl V)
    {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) (hPG : ∀ v s, A.get (A.set v s) = v) :
    parsedChecked (serverBinding O U "checked" sv el) =
      (setupA (checked O) A (checkedRule O) s ((el.defaultChecked.map O.toBool).getD false)).2

theorem server_textarea_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (c : String)
    (el : SEl V) (ht : el.tag = "textarea") (hne : O.strictEq sv (O.str "") = true → c = "")
    {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) (hPG : ∀ v s, A.get (A.set v s) = v) :
    parsedText (serverBinding O U "value" sv el) c = (setupA (textValue O) A (valueRule O) s c).2
```

A checkbox group member is checked on the server exactly when the client's effect of step 5.b of BindGroup checks it, for a nullish or truthy value whose `includes` is the search of an Array or String ([[ref:bind.server.group]], [[ref:bind.server.group-nullish]]); for a falsy value that is not nullish, such as `''` with a member whose `value` is `""`, they differ (`server_group_falsy_differs`). The specification states both rules; a NOTE after [[ref:bind.server.group-nullish]] now records the difference, which the correction of the reference for nullish values (sveltejs/svelte#19258) keeps. A radio member agrees when IsStrictlyEqual and SameValue agree (`server_group_radio_agrees`, false for NaN and for 0 and -0). `server_open_agrees` ([[ref:bind.server.open]]), `server_checked_agrees` ([[ref:bind.server.checked]], [[ref:bind.server.default-checked]]), `server_value_default_agrees` ([[ref:bind.server.default-value]]; `server_input_default` states the rule of [[ref:attr.server.default-value]] for an input without a binding, where a `value` that is undefined or null does not suppress `defaultValue`), `server_textarea_agrees` ([[ref:bind.server.textarea]], [[ref:bind.value.textarea]]), `server_content_agrees` (`textContent` and `innerText`, [[ref:bind.server.content]], [[ref:bind.content.set]], [[ref:bind.content.nullish]]), `server_inner_html_agrees` (a truthy value; the serialization of the HTML parser is not modelled) and `server_select_agrees` (a value that is not undefined, null included, [[ref:bind.server.select]], [[ref:bind.select.single]]) connect the server output to `checked`, `setupA`, `textValue`, `content` and `selectSingle`. A `textarea`, or an element with `bind:textContent` or `bind:innerText`, bound to the empty String renders its children on the server while the client empties it (`server_textarea_empty_differs`); hydration then changes the element.

### Markup and spread attributes {#sec-annex-d-render-bindings-events-ext-markup}

`clean c ns` is CleanFragmentNodes ([[ref:sec-cleanfragmentnodes]]) with steps 1 to 8. In step 5, `p` is the previous node of `nodes` with the value that step 5 has already given it, and a text node that step 5 emptied counts with the empty value; this is how the reference reads the step (`<p>a <!--x--> <!--y--> b</p>` renders `a  b`, with two spaces). `inferNs`, `childNs` and `elementNs` are InferFragmentNamespace, ChildNamespace and ElementNamespace ([[ref:sec-inferfragmentnamespace]], [[ref:sec-childnamespace]], [[ref:sec-elementnamespace]]), with the classification of an element by its tag name (`clsOfName`). `merge` and `withRemoved` are steps 1 to 3 of [[ref:sec-applyspreadattributes]] with the object semantics of property assignment, `spreadAction` the decision of step 6 for one key, and `sehStep` steps 3 to 7 of [[ref:sec-applyspreadeventhandler]] for a type that is not delegated.

```lean
theorem clean_sig (c : WCtx) (ns : List WNode) :
    (clean c ns).flatMap sig = (step1 c ns).flatMap sig

theorem clean_head (c : WCtx) (hp : c.preserved = false) (ns : List WNode) (s : List Char)
    (rest : List WNode) (h : clean c ns = .text s :: rest) : ∃ x xs, s = x :: xs ∧ isWs x = false

theorem clean_removable (c : WCtx) (hp : c.preserved = false) (hr : c.removable = true)
    (ns : List WNode) : .text [' '] ∉ clean c ns

theorem collapse_between (r : Bool) (k k' : Nat) (s : List Char) (hs : s ≠ []) (hw : s.all isWs = true)
    (rest : List WNode) :
    step5 r (some (.other k)) (.text s :: .other k' :: rest) =
      (if r then [] else [.text [' ']]) ++ .other k' :: step5 r (some (.other k')) rest

theorem infer_svg (inh : Ns) (nodes : List NNode)
    (h : ∀ l ∈ nodes.flatMap leavesOf, SvgLeaf l) (he : ∃ n ∈ nodes, ∃ name, n = .elem name .svg) :
    inferNs inh .rootLike nodes = .svg

theorem merge_last (items : List (String × V)) (k : String) : oget (merge items) k = lastOf items k

theorem merge_removed (null : V) (prev next : Obj V) (k : String) (hp : ohas prev k = true)
    (hn : ohas next k = false) (hd : k.startsWith "$$" = false) :
    oget (withRemoved null prev next) k = some null

theorem seh_invariant (O : SOracle V) (undef : V) (hu : O.nullish undef = true) (vs : List V) :
    (sehRun O false undef vs).listeners = if O.nullish (sehRun O false undef vs).cur then 0 else 1
```

White space processing keeps every code point that is not white space and every other node, in order ([[ref:markup.whitespace.nbsp]], [[ref:markup.whitespace.server]]); it trims the start of a fragment ([[ref:markup.whitespace.trim-edges]]), removes removable single spaces ([[ref:markup.whitespace.removable]]) and collapses white space between two other nodes to one space ([[ref:markup.whitespace.collapse-between]], [[ref:markup.whitespace.svg-text]]); `expr_neighbours_kept` restates that a text node between expression tags is kept ([[ref:markup.whitespace.interior]]). A fragment of SVG elements is SVG and a fragment with an element that is neither SVG nor MathML is HTML (`infer_svg`, `infer_html`, [[ref:ns.root-inferred]]); without elements the namespace option decides (`infer_inherited`, [[ref:ns.option]]); `ns_svg_root_element`, `ns_nested_foreign` and `ns_foreign_object` restate [[ref:ns.svg-root-element]], [[ref:ns.nested-foreign]], [[ref:ns.foreign-object]], [[ref:ns.children-svg]], [[ref:ns.children-mathml]] and [[ref:ns.children-html]]. The last attribute or spread property of a name wins ([[ref:attr.spread.merge]], [[ref:event.spread.precedence]]) and a property that disappears gets null, which step 6.k removes ([[ref:attr.spread.removed]]); `action_skipped` ([[ref:attr.spread.skipped]]) and `action_event` ([[ref:event.spread.handler]], [[ref:event.spread.other-case]], [[ref:attr.runtime.event-not-attribute]]) restate the order of the conditions of step 6. A spread event handler of a type that is not delegated has one managed listener exactly while its value is neither undefined nor null, so an event calls it at most once and calls nothing for a nullish value ([[ref:event.spread.update]]); `seh_ref_twice` evaluates the truthiness test of the reference, which attaches two listeners after `0` and a function ([[ref:sec-annex-f-spread-update]]).

### Not proved {#sec-annex-d-render-bindings-events-ext-not-proved}

- **Dispatch with `stopPropagation()` on several roots.** `nostop_delegs`, `nostop_all_delegated` and `nostop_managed_boundary` assume that no handler stops propagation; with `stopPropagation()` the theorems of [[ref:sec-annex-d-render-bindings-events-dispatch]] apply, and the agreement with `dispatch` of [[ref:sec-annex-d-render-events]] is still only `delegation_eq_dispatch` for one root. The step of DispatchDelegated that a global boundary skips (step 7.b) is part of `walkedBy`, read from the algorithm, not from a requirement. `xDispatch_refines` needs that no handler throws or that the path has no bubble-phase managed listener of the type: a throwing delegated handler that a managed listener walks skips that listener's handler, so `xDispatch` then differs from `domDispatch` by design.
- **Events on components and the replay of `load` and `error`** ([[ref:sec-event-callback-props]], [[ref:sec-event-replay-hydration]]) are not modelled.
- **Connection to `render`.** None of the models is connected to `render`, `mount`, `update` or the reactivity machine: the timing of bindings is an order of steps (an assignment, an event, a tick), not batches and flushes. The executable of `render` now lowers with `clean` (with the step 7 of [[ref:markup.whitespace.pre-newline]], which `step7` of this clause does not implement for a first text node that continues after the line feed, [[ref:sec-annex-d-render-unify-ws]]), `inferNs`, `childNs` and `elementNs` of this clause ([[ref:sec-annex-d-render-unify]], `cleanN_proj`); `Lower.cleanWs`, which it used before, read the previous node of step 5 with its unprocessed value and rendered `<p>a <!--x--> <!--y--> b</p>` as `a b` where `clean` and the reference give `a  b`.
- **Namespaces.** The `a` and `title` rules of IsSvgElement ([[ref:ns.svg-a-title]], [[ref:ns.svg-a-children]]) are not in `clsOfName`; they are in the lowering of [[ref:sec-annex-d-render-unify-ns]] (`isSvgEl`), without a theorem. The elements outside foreign content ([[ref:sec-namespace-foreign-breakout]]) are not modelled; ChildNamespace classifies an element by its name even when ElementNamespace creates it in the HTML namespace, which the HTML parser and the reference do not do; the generated tests give such elements no children.
- **Step 6 of ApplySpreadAttributes** is here a decision per key over oracle facts (`SFacts`); its effect on the DOM is modelled by `Spread.apply` of [[ref:sec-annex-d-render-unify-spread]], with the invariants of the content attributes of every reachable state and of plain keys, the calls of setAttribute and the order of `type` before `value`.
- **Read-only event tables.** `roEvents` and `roByName` are transcriptions that no theorem constrains; the generated tests check 18 of their names against the reference (not `buffered`, `seekable`, `played`, `focused` and the dimension bindings).
- **Untested models.** `currentTime`, `paused`, `muted`, `volume`, `playbackRate`, `bind:files`, `buffered` and the dimension bindings have theorems but no generated tests: the executable has no family for them.
- **Restating theorems.** `nostop_eq_plan`, `reset_canceled`, `group_throws`, `focused_programmatic`, `hydrate_group_radio_same`, `ro_destroy_kept`, `ct_nan_no_write`, `server_omitted`, `expr_neighbours_kept`, `ns_svg_root_element`, `ns_nested_foreign`, `ns_foreign_object`, `action_skipped`, `action_event` and `seh_ref_twice` follow from the definitions in a few steps; they are kept as checks of the definitions against the requirements they cite and are not counted as formalization.

### The executable {#sec-annex-d-render-bindings-events-ext-executable}

`svelte-model bind-events-ext` reads an object with a `family`: `xdispatch` (a path as for `bind-events`, with the labels that stop propagation, stop immediate propagation and throw; it writes the calls, their nodes, `currentTarget` in each and the reported exceptions), `ro`, `selmulti`, `reset`, `resync`, `hgroup`, `server`, `scroll` (a busy period, an initial position and timed steps; it writes the positions scrolled to and the bound value), `ws` (nodes and a context; it writes the nodes of CleanFragmentNodes) and `ns` (a fragment, its parent and the names of its elements; it writes the namespace of the fragment and of each element). The front end `tools/lean-render-bindings-events-ext-run.lean` reads an array of such objects.

### Generated tests {#sec-annex-d-render-bindings-events-ext-tests}

`node tools/gen-lean-render-bindings-events-ext-tests.js` (`--seed`, default 1, `--count`, default 12, `--out`) writes 104 tests into `tests/suite/90-formal-render-bindings-events-ext/`: 12 `xdispatch` (random trees with `onclick` as attributes and in spread objects, `onclickcapture`, native and managed listeners in attachments, disabled `fieldset` elements and listeners on `svelte:window`, `svelte:document` and `svelte:body`, whose handlers do nothing, stop propagation, stop immediate propagation or throw; the handlers that run, `currentTarget` and the reported exceptions of a bubbling and a non-bubbling click on every element), 12 `hgroup` (a component placed before a group toggles checkboxes or checks one radio button before hydration; when a radio group ends with two checked members, the checked properties after hydration are not asserted), 6 `selmulti`, 6 `reset`, 6 `resync`, 14 `server` (one per binding kind, mode `server`, including a `select` with a `defaultValue` and a null value), 18 `ro` (each name of the event table except those listed in [[ref:sec-annex-d-render-bindings-events-ext-not-proved]], with a function binding that records every assignment; the bindings of `svelte:window` and `svelte:document` receive an event after their component is destroyed, media elements are not destroyed), 6 `scroll` (`bind:scrollY` with `scroll` events and assignments made 550 ms after the previous step), 12 `ws` (fragments in `p`, `svg`, SVG `text` and `pre`, on the client, after hydration and parsed from the server output) and 12 `ns` (client mode, at least two elements each). Against the reference implementation 166 runs pass and 4 fail, all on known defects of the reference: `selmulti-005` in two modes ([[ref:sec-annex-f-select-initial]]), `server-001` ([[ref:sec-annex-f-default-value-server]]) and `server-008` ([[ref:sec-annex-f-group-nullish]]). `node tools/check-lean-tests.js --only render-bindings-events-ext` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-bindings-events-ext-simplifications}

- **Values.** Every JavaScript value is a parameter with oracles; the executable's values are integers, Strings, Booleans, `null`, `undefined`, Arrays and objects compared by identity. Numbers are integers in the executable, so NaN and -0 are only in the theorems.
- **Time.** The scroll bindings are a model of time in milliseconds with a busy period, and a change of the bound value is a difference of positions (`DecidableEq`); `currentTime` is a model of the last value and the frame loop as steps; the tick of the resynchronisation is a step.
- **Media.** `paused` models a `play()` that is rejected or not; `muted` has setup, assignments and `volumechange` events; `volume` and `playbackRate` are modelled at setup only; the bindings of BindProperty go on after the destruction, as step 2 of [[ref:sec-bindproperty]] says, and the other read-only media bindings stop, which no requirement states.
- **Groups.** `checkboxGroup` of [[ref:sec-annex-d-render-bindings-events]] checks a member with `includes` for any bound value; the falsy values of step 5.b.i of [[ref:sec-bindgroup]] are only in `memberEffectX`. `hydrateGroup` takes the server's checked members from `ssrGroupChecked`, which follows [[ref:bind.server.group-nullish]].
- **Server output.** Throwing `includes` on the server, the escaping of contents and attribute values and the serialization of `innerHTML` by the HTML parser are not modelled; the parsed value of a content is the rendered String.
- **White space** has no `{@html}` or `textarea` content; the parent of the fragment enters only through the context `WCtx` (whether white space is preserved, single spaces are removable, the parent is `pre`).
- **Namespaces** take the classification by tag name; the walk of step 2.b of InferFragmentNamespace is given the leaves of each block in document order.
- **Spread attributes.** An object is a list of keys in the order of their first assignment; the reordering of array-index keys by ECMA-262 OrdinaryOwnPropertyKeys, which object spread in step 2.a observes, is not modelled.
- **Spread event handlers** are modelled for the types that are not delegated, by the number of managed listeners; delegated types use SetDelegatedHandler, covered by the dispatch models.

## Transitions of removable units {#sec-annex-d-render-motion-units}

`SvelteRender/MotionUnits.lean` extends the machine of [[ref:sec-annex-d-render-motion]] from `#if` blocks to every removable unit of [[ref:sec-intros-outros]]: branches of `#if` blocks, items of keyed `#each` blocks, `#key` blocks and the units of `<svelte:element>`, with a template of elements and blocks nested in one `<svelte:boundary>`. It models UpdateBranchSlot ([[ref:sec-updatebranchslot]]) and the update of a keyed each block ([[ref:sec-createeachblock]]) with outro groups ([[ref:transition.outro.each-group]], [[ref:transition.outro.each-group-resume]]) and AnimateEachUpdate ([[ref:sec-animateeachupdate]], [[ref:sec-applyanimation]]: the fixing of removed items, the selection of the items that move, the animation function called with the old and new rectangles in a list layout, the animation run); GetTransitionConfiguration with function references and parameters read when it runs ([[ref:transition.name.lazy]], [[ref:transition.params.lazy]]), deferred configurations called once per run ([[ref:transition.fn.deferred]]) and functions that throw, which make the boundary show its `failed` snippet ([[ref:transition.fn.error]]); the teardown view of outros ([[ref:transition.outro.teardown-view]]); and the intro option with content that appears when promises settle ([[ref:transition.intro.async]]) and with nested calls of `mount` (the implementation-defined value of IntrosEnabled after them is a parameter, Annex E). `SvelteRender/MotionUnitsInv.lean` holds the theorems, `SvelteRender/MotionUnitsCommand.lean` the subcommand `motion-units`, `SvelteRender/AxiomsMotionUnits.lean` the axiom audit of every theorem.

### Theorems {#sec-annex-d-render-motion-units-theorems}

A run is outstanding for the removal `p` (`outb`) when it is an outro that reports to `p`, is active, not aborted and not finished; a removal is pending (`pendb`) when it is neither cancelled nor completed; `rem` is its counter and `cnt` its number of outstanding outros. `Good` holds the facts about runs and managers that the proofs use ([[IntroRun]] is a run that reports to no removal; a run that reports to a removal is an outro of a manager and the removal exists).

- `pauseUnit_counts`: for a state that satisfies `Good`, after PauseTransitions of a unit ([[ref:sec-pausetransitions]]), unless the boundary failed, the new removal, while it is pending, has a counter equal to its number of outstanding outros; the other removals keep `rem - cnt`; `Good` holds. The proof goes through TransitionOut ([[ref:sec-transitionout]]) for each entry of TransitionsOf (`OStep.transitionOut`, `OStep.fold`): a manager without an `out` part calls the closure at once, a manager with one adds an outstanding outro, which may finish at once (RunTransition, StartRun and FinishRun of a run of duration 0, `Step.runTransition`, `Step.startRun`, `Step.finishRun`), and a function that throws fails the boundary. The counter is the length of TransitionsOf and each entry performs TransitionOut once; `tOfL_mgr` proves only that every entry is a manager of the state (that TransitionsOf has no duplicates is not proved, and the balance does not need it).
- `finishRun_closure`: for a state that satisfies `Good`, when an outstanding outro of a pending removal whose counter equals its number of outstanding outros finishes ([[ref:sec-finishrun]]), `done` is called exactly when it was the last outstanding outro, and otherwise the equality still holds; every other pending removal keeps its balance.
- `sweepU_group`: while an item of an outro group of an each block is not finished (its removal has not called `done`, or was cancelled), the sweep of the units of the block keeps every item of that group with its key, state and group ([[ref:transition.outro.each-group]]): no item of the group is destroyed, also when the sweep of other items cancels removals on the way, because destruction never finishes a removal (`destroyL_mono`, `sweepU_mono`). Whether an item is finished is the `done` of its PauseTransitions, which is related to the end of its outros only by the two theorems above.

- `slot_nested` and `each_nested` (`MotionNested.lean`, [[ref:transition.outro.nested-change]]): after the update of an `#if`, `#key` or `<svelte:element>` slot or of a keyed each block, for any functions that create content and update it, a unit whose key is not selected has the content it had before, so a change of a nested block is not applied to it. The content of a unit with the selected key is that function's update of the content it had, also when the unit was being removed (or it is new). Svelte 5.59.2 applies a change made by a user effect of the same flush ([[ref:sec-annex-f-outro-deferred-commit]]).

The first three are results about single operations under the hypotheses `Good` and `rem = cnt`. Their versions on every reachable state (`reach_counts`, `reach_finishRun_closure`), with the ownership of outros and the one place of a manager that they need, are proved in [[ref:sec-annex-d-render-motion-int]].

The following lemmas restate the definitions and are not counted as a formalization of the requirements they mention: `decr_idle` (the closure does nothing once its removal is completed or cancelled: the guard of the closure), `getConfig_cached` (step 1 of GetTransitionConfiguration: a second call returns the cached configuration; it is not a theorem about reversal, so [[ref:transition.fn.reuse]] is not proved on this machine), `failCheck_cancels` (after the one boundary of the model has failed, every removal is cancelled and TransitionIn and TransitionOut do nothing, as `failCheck`, `transitionIn` and `transitionOut` are written; which boundary receives the exception, the subject of [[ref:transition.fn.error]], is not modelled).

### Not proved {#sec-annex-d-render-motion-units-not-proved}

- **The invariant on every reachable state.** In this clause, that `done` is called exactly when the last outro of a removal finishes, and at most once, is proved for PauseTransitions and FinishRun from a state that satisfies the hypotheses. That every operation keeps the hypotheses, with the ownership of outstanding outros by the units being removed and the one place of a manager in the tree, is proved in [[ref:sec-annex-d-render-motion-int]] (`reach_all`, `Acc.own`, `Acc.nd`, `reach_counts`, `reach_finishRun_closure`).
- **Outro groups.** `sweepU_group` is about one sweep of one block; outro groups on the tree of every reachable state are proved in [[ref:sec-annex-d-render-motion-int]] (`reach_swept`, `reach_item_waits`).
- **Animations and each blocks.** Which items AnimateEachUpdate animates, from which rows, and that every key has an item after an update are computed by the machine and checked by the generated tests, not proved.
- **Reversal, reuse and errors.** The theorems of reversal, of [[ref:transition.fn.reuse]] and of the choice of the boundary of [[ref:transition.fn.error]] are those of the `#if` machine of [[ref:sec-annex-d-render-motion]], if any; none is proved on this machine.
- **Connection to the `#if` machine and to `update`.** No simulation or refinement theorem relates this machine to the `#if` machine of [[ref:sec-annex-d-render-motion]], so the theorems of that machine (TransitionsOf, local and global intros, reversal, removal at the last closure, cancelled removals that stay cancelled) are not transferred to the other units. The machine has its own template; it is not connected to `render`, `mount` and `update` of [[ref:sec-annex-d-render-theorems]].
- **Intro option.** `later` content and nested calls of `mount` are in the machine and the executable, but no theorem is stated about them and the generator does not write tests of them.

### The executable {#sec-annex-d-render-motion-units-executable}

`svelte-model motion-units` reads a template (`prog`: elements with directives, an `animate:` configuration and a teardown variable, `#if`, `#key`, keyed `#each` and `<svelte:element>` blocks, `later` content and nested `mount` calls), configurations, transition functions (whether they throw, return a deferred configuration, and the configuration per parameter), the initial values of variables, the intro option, the value of IntrosEnabled after a nested `mount`, and steps (flushes that write variables, animation frames up to a time, the settling of promises). After each step it writes the elements in the document, the `inert` elements, the elements with transition styles, the fixed items, whether the boundary failed and the elements of finished items that wait for their outro group; at the end, the log of each element (calls of transition functions with the value of the parameters expression and the `direction` of the third argument, calls of deferred configurations, transition events, `tick` calls, calls of animation functions with the tops of the rectangles, values that teardowns read), the starts and ends of runs on the clock, each run with its configuration and the [[Global]], [[Intro]] and [[Outro]] of its directive, and the outros that reuse a configuration.

### Generated tests {#sec-annex-d-render-motion-units-tests}

`node tools/gen-lean-render-motion-units-tests.js` (`--seed`, default 1, `--count`, default 40, `--model`, `--out`, `--check`) writes 60 tests into `tests/suite/90-formal-render-motion-units/`: 40 `units` (random templates of `#if`, keyed `#each`, `#key` and `<svelte:element>` blocks nested up to two levels, with transition functions and parameters that are state, deferred configurations and teardowns that read state, and flushes that write one or two variables at chosen clock times; modes `client` and `hydrate`, or `client` only when the template has `<svelte:element>`, because of the defect of the reference in which IntrosEnabled is true after each run of that block), 10 `anim` (a keyed each block whose element has `animate:`, reordered, grown and shrunk, with a layout of rows of height 10 installed by the test), 5 `error` (a function that throws for an intro or an outro) and 5 `group` (items of a keyed each block whose intros have finished and an item whose intro is running, removed in one update that also writes the variable that the teardowns read, so that the reversed item finishes first and waits for its outro group; sometimes one item is selected again). Each transition function logs its element, the value of its second argument and the `direction` of its third. A test cites the requirements that the model's run of it exercises: its runs (direction, [[Global]], delay, reversal), its log (calls with a changed function or parameter, deferred configurations called more often than the function, animation calls, teardowns after outros that see a value other than the current one), its observations (inert, fixed and waiting items, coexisting contents of a key block, toggled and replaced `<svelte:element>` units, the failed boundary) and the difference between the modes `client` and `hydrate` ([[ref:transition.intro.hydrate-option]]), not the template alone. It leaves out the scenarios of [[ref:sec-annex-d-render-motion-tests]] that the harness cannot compare, writes of a variable of a block inside content that is being removed, and removed animated items with a running animation. With the default options, all 92 runs pass against the reference implementation; seeds 2, 3, 11 and 12 with 80 scenarios each (120 tests) also pass. `node tools/check-lean-tests.js --only render-motion-units` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-motion-units-simplifications}

- **Template.** One boundary encloses the template; each blocks are keyed, without `:else`, and the body of an animated each block is one element; await blocks, render tags and components are not in the machine. Variables are lists of naturals.
- **Order.** The order of the units in the machine is not the order of the DOM nodes; each element has its own log, so the order of the operations on different elements is not observed (Annex E).
- **Layout and AnimateEachUpdate.** The rectangles of animated items are rows of height 10 (`rowTop`), a fixed definition of the model and not a parameter: the `from` and `to` of AnimateEachUpdate are the indices of the item among the shown items of the block before and after the update, and measuring (steps 2 and 4 of ApplyAnimation) is not modelled otherwise.
- **The animation function.** ApplyAnimation plays a fixed configuration (an index in the template): the function reference and the parameters of `animate:` are not evaluated, so [[ref:animate.params]] is not covered.
- **Parameters.** A transition function receives a parameter that is a natural number or, without a parameters expression, no value; the model logs `none` and the tests compare the empty object of [[ref:transition.fn.params-default]] (that it is a new object is not observed).
- **Microtasks and frames.** As in [[ref:sec-annex-d-render-motion-simplifications]]: what RunTransition defers to a microtask happens in the flush, and `tick` at the clock time at which a run starts is not modelled.
- **Values.** The text of the declarations that `css` returns is not modelled; numbers are exact rationals.

## Render unification {#sec-annex-d-render-unify}

The files `SvelteRender/Unify*.lean` replace, in the subcommand `render` ([[ref:sec-annex-d-render-executable]]), the lowering of `SvelteRender/Lower.lean` by one that takes the static steps of chapter 02 from their models of [[ref:sec-annex-d-render-bindings-events-ext-markup]] instead of the approximations `Lower.cleanWs`, `Lower.elementNs` and `Lower.childNs`, read `<svelte:options>` at run time and lower render tags with a conditional callee; and they model the effect of ApplySpreadAttributes on the element, as a separate model. `render`, `mount` and `update` are unchanged (they are defined on the core language, which the lowering produces), so the theorems of [[ref:sec-annex-d-render-theorems]] hold for the new lowering as for the old one. The theorems are listed in `SvelteRender/AxiomsUnify.lean` (86 theorems) and depend on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. ECMAScript is a parameter (the oracle `SO` of JavaScript values, the facts `EK` of the element), never an axiom.

| File | Content |
|---|---|
| `SvelteRender/UnifyWs.lean` | `cleanN`: CleanFragmentNodes on the nodes of `SvelteCore`, and its projection on `cleanP` (`Markup.clean` with the step 7 of [[ref:markup.whitespace.pre-newline]]) |
| `SvelteRender/UnifyLower.lean` | the lowering that `render` uses: `lowerFragU`, IsSvgElement (`isSvgEl`), the namespace of a fragment (`fragNs`), SvelteElementNamespace, `runOptions`, `condCall` |
| `SvelteRender/UnifySpread.lean` | ApplySpreadAttributes on an element (`apply`, `runs`) and its invariants |
| `SvelteRender/UnifyCommand.lean` | the subcommand `render-unify` ([[ref:sec-annex-d-render-unify-executable]]) |
| `SvelteRender/UnifyExamples.lean` | `#guard` checks of the lowering |
| `SvelteRender/AxiomsUnify.lean` | the axiom audit |
| `tools/gen-lean-render-unify-tests.js` | the test generator ([[ref:sec-annex-d-render-unify-tests]]) |
| `tests/suite/90-formal-render-unify/` | its generated tests |

### White space {#sec-annex-d-render-unify-ws}

`cleanN c ns` performs the steps of CleanFragmentNodes ([[ref:sec-cleanfragmentnodes]], steps 1 to 8, with the previous node of step 5 as step 5 left it) on the nodes of `SvelteCore`, and the lowering applies it to every fragment, with step 4 computed from the namespace of the fragment and the enclosing `text` elements, step 7 for a `pre` parent, and step 1 removing comments, `<svelte:options>` and the `title` elements of `svelte:head` (which the lowering places after the other content of `svelte:head`). The projection `proj` maps a node to the node of the clause.

Step 7 is modelled as [[ref:markup.whitespace.pre-newline]] requires it (`step7P`): a line feed, optionally preceded by U+000D, at the start of the first text node of a `pre` element is removed from its value, and the node is removed when nothing is left. The text of step 7 removed only a first text node whose value is exactly U+000A or U+000D U+000A, which kept the line feed of `<pre>` + LF + `x</pre>`, against the requirement, the HTML parser, the reference and the test `02-markup/ws-pre-newline`; this model found the defect, and step 7 and `Markup.step7` (`BindEventsExtMarkup.lean`, with `step7_sig` proved again) were corrected to it. `cleanP` is `Markup.clean` with `step7P`; `cleanP_clean` states that the two are equal when white space is not preserved or the parent is not a `pre` element, which was the only case in which they differed before the correction.

```lean
theorem cleanN_proj (c : Markup.WCtx) (ns : List Node) :
    (cleanN c ns).map proj = cleanP c (ns.map proj)

theorem cleanN_pre_newline (c : Markup.WCtx) (hp : c.preserved = true) (hpre : c.parentPre = true)
    (ns : List Node) (lf s : List Char) (rest : List Markup.WNode)
    (hlf : lf = ['\n'] ∨ lf = ['\r', '\n'])
    (h : (step1N c ns).map proj = .text (lf ++ s) :: rest) :
    content ((cleanN c ns).map proj) = content (.text s :: rest)

theorem cleanN_others (c : Markup.WCtx) (ns : List Node) :
    (cleanN c ns).filter (fun n => !isTextN n) = (step1N c ns).filter (fun n => !isTextN n)

theorem cleanN_from (c : Markup.WCtx) (ns : List Node) : From ns (cleanN c ns)
```

So the white space processing of `render` is the model of the clause (`cleanN_proj`), and the theorems of that model hold for it (`cleanN_sig`, `cleanN_head`, `cleanN_removable`: [[ref:markup.whitespace.nbsp]], [[ref:markup.whitespace.trim-edges]], [[ref:markup.whitespace.removable]]). In a fragment whose white space is preserved, the content (the code points of the text nodes and the other nodes, in order) is that of step 1 without one leading line feed of a `pre` element (`cleanN_pre_newline`, [[ref:markup.whitespace.pre-newline]]), and otherwise the nodes of step 1 unchanged, an expression tag first included (`cleanN_pre_kept`, [[ref:markup.whitespace.pre]], [[ref:markup.whitespace.pre-newline-value]]); these two follow directly from `step7P`. White space processing keeps every node that is not a text node, the same nodes in the same order (`cleanN_others`), and creates no node: every node of the result is a node of the input, or a text node of the input with another value (`cleanN_from`). The old lowering removed comments before step 5 and read the previous node unprocessed: for `<p>a <!--x--> <!--y--> b</p>` it gave `a b`, where the clause and the reference give `a  b` (`UnifyExamples.lean`, and the generated tests `wsgap-*`).

The context `WCtx` of each fragment (whether white space is preserved, the value of `removable` by steps 4.a and 4.b, whether the parent is a `pre` element) is computed by the lowering from its `FCtx` (`wctx`, `FCtx.inside`, `FCtx.below`); that it is the context the clause describes is the definition of the lowering, not a theorem ([[ref:sec-annex-d-render-unify-not-proved]]).

### Namespaces and `<svelte:options>` {#sec-annex-d-render-unify-ns}

The lowering classifies a regular element with IsSvgElement and IsMathMLElement ([[ref:sec-issvgelement]]) including the `a` and `title` rules: `isSvgEl` is IsSvgElementByAncestry, from the classification of the nearest enclosing regular element through blocks, snippet blocks, components and special elements, or an `a` element without a nearest enclosing regular element in the sense of [[ref:sec-content-restrictions]] with a child regular element, other than `svg`, whose tag name is an SVG element name ([[ref:ns.svg-a-title]], [[ref:ns.svg-a-children]]). The namespace of a fragment is InferFragmentNamespace (`Markup.inferNs`) with its parent (a regular element, the component root, a component or snippet block, or a block or `svelte:boundary`), and an element is created in ElementNamespace (`Markup.elementNs`) with whether it has an enclosing regular element; the static namespace of `svelte:element` is SvelteElementNamespace ([[ref:sec-svelteelementnamespace]]) with its step 2 (the namespace in which the nearest enclosing regular element is created, HTML inside `foreignObject`, the `namespace` option at a component or snippet block) and its step 3 (the `namespace` option, also inside `svelte:head`, where the walk of step 2 does not stop). `runOptions` reads the `namespace` and `preserveWhitespace` attributes of `<svelte:options>` (SvelteOptionsRecord, [[ref:sec-svelteoptionsrecord]]): the namespace is the inherited namespace of the root fragment and the namespace of step 3 of SvelteElementNamespace ([[ref:ns.option]], [[ref:options.element.namespace-uri]]), and `preserveWhitespace` preserves the white space of every fragment of the component ([[ref:markup.whitespace.preserve-option]]). These are definitions used by the executable and checked by `#guard` and by the generated tests; no theorem is stated about them.

### Render tags with a conditional callee {#sec-annex-d-render-unify-rcall}

A render tag `{@render (t ? a : b)(args)}` or `{@render (t ? a : b)?.(args)}`, whose branches `a` and `b` are snippet identifiers or `null` or `undefined`, is lowered to an `#if` block on `t` whose branches are the render tags of `a` and `b` (a nullish branch renders nothing in an optional call; in a call that is not optional it is outside the model, [[ref:render.nullish]]), and to the render tag of `a` when both branches are the same identifier. This is RenderRenderTag ([[ref:sec-renderrendertag]]) for these callees: the block effect evaluates the callee, ToBoolean of `t` selects the snippet, two distinct snippet blocks are distinct snippets, so the content is kept exactly while the same branch is selected ([[ref:render.callee-change]]) and updated in place when only the arguments change ([[ref:render.args-reactive]]); `if_same_branch_keeps` and `if_switch_new` of [[ref:sec-annex-d-render-theorems]] apply to it. That the lowering is RenderRenderTag is argued here, not proved.

### ApplySpreadAttributes on the element {#sec-annex-d-render-unify-spread}

`Spread.apply` performs steps 1 to 7 of ApplySpreadAttributes ([[ref:sec-applyspreadattributes]]) on an element `ElS` (its content attributes, its properties and the trace of the DOM operations, each tagged with the key that caused it), with the merged object of `Markup.merge` and `Markup.withRemoved`, step 4, step 5 (`type` first on an `input`) and the whole of step 6 (6.b to 6.m, including 6.j before 6.c and the condition of 6.c on an attribute that the element still has). `Spread.runs` is a sequence of applications from an element without attributes, as the render effect of an element with a spread attribute performs them ([[ref:attr.spread.update]]). This model is not connected to `render`: the core language has no spread attribute ([[ref:sec-annex-d-render-unify-not-proved]]).

Step 6.e is modelled as [[ref:sec-event-spread]] states it ([[ref:event.spread.handler]], [[ref:event.spread.other-case]]) and as the reference does: a key that starts with exactly `on`, the key `on` included, is an event handler, and a key of more than two code points that starts with `On`, `ON` or `oN` is skipped. The text of step 6.e applied its condition "longer than two code points" to both cases, which made the key `on` an attribute; this model found the difference, and step 6.e was corrected (with [[ref:attr.runtime.event-not-attribute]], which had said that every spread key starting with `on` in any case is not set, against [[ref:event.spread.other-case]]). For a `defaultValue` or `defaultChecked` key whose value is undefined or null, step 6.k removed the attribute of the key, which leaves the property unchanged, while the reference assigns the property, as step 9.b of ApplyAttribute does without a spread (`<input {...{defaultValue: null}}>` and `<input defaultValue={null}>` both give `value="null"`); step 6.k now excludes these two names, and the model (here and `spreadAction` of `BindEventsExtMarkup.lean`) follows it; no generated test covers it.

```lean
theorem spread_attr_reach (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hp : Plain E k)
    (seq : List (List (String × V))) (hother : ∀ k' ∈ seqKeys seq, k' ≠ k → E.norm k' ≠ k) :
    AttrOK O (runs O E seq).1 (runs O E seq).2 k

theorem spread_attrs_reach (O : SO V) (E : EK) (seq : List (List (String × V))) (n : String) (v : V)
    (h : (runs O E seq).1.attrs n = some v) : ∃ k ∈ seqKeys seq, GoodKey O E k n v

theorem spread_setAttr_reach (O : SO V) (E : EK) (seq : List (List (String × V))) :
    ∀ o ∈ (runs O E seq).1.trace, GoodOp O E o

theorem spread_type_first (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (items : List (String × V))
    (hin : E.input = true)
    (ht : ohas (step4 O (withRemoved O.null prev (merge items))) "type" = true)
    (hv : ohas (step4 O (withRemoved O.null prev (merge items))) "value" = true) :
    ∃ A B, (apply O E s prev items).1.trace = s.trace ++ A ++ B ∧
      (∀ o ∈ A, o.key = "type") ∧ (∀ o ∈ B, o.key ≠ "type")
```

- `spread_attr_reach` is an invariant of every reachable state: for a key `k` that is applied as a plain content attribute (`Plain`: not `class`, `style`, `autofocus`, `value`, `checked`, `type`, `selected`, `defaultValue` or `defaultChecked`, not starting with `$$`, not an event handler or skipped by step 6.e, normalized to itself and without a property setter) and such that no other key of the attributes and spread objects of the sequence normalizes to `k`, the attribute is the value of the key in the last merged object when that value is not a function, and it is absent when the value is undefined or null or the key is in no merged object; a key that disappears gets null by step 3 and its attribute is removed ([[ref:attr.spread.merge]], [[ref:attr.spread.removed]], [[ref:attr.spread.update]]). The condition on the other keys is necessary: in the HTML namespace `Data-A` normalizes to `data-a`, and the reference renders `{'data-a': 'l', 'Data-A': 'u'}` as `data-a="u"`. It holds for any key of an element whose normalization is the identity (SVG, MathML, custom elements), and for an HTML element whenever no two keys of the sequence differ only in case or by an alias. The laws `Lawful` of the oracle are hypotheses: SameValue implies equality, null and undefined are nullish. A function value leaves the attribute as it was (step 6.m), which the invariant does not constrain and the generated tests observe.
- `spread_attrs_reach` is an invariant of every reachable state: every content attribute `n` that the element has, with the value `v`, was set by setAttribute for a key `k` of the sequence with `GoodKey`: `n` is the normalization of `k` (step 6.i), `v` is neither a function nor undefined or null, and `k` does not start with `$$` or exactly `on`, is not a key of more than two code points that starts with `On`, `ON` or `oN`, and is not `class`, `style`, `autofocus`, nor the key `value` on an element that is not a custom element ([[ref:attr.spread.skipped]], [[ref:attr.spread.value]], [[ref:event.spread.handler]], [[ref:event.spread.other-case]]). The condition is on the key: a key `VALUE` on a `div` is normalized to `value` and set with setAttribute, as the clause says and the reference does (`<div value="v">`). Its proof carries two invariants along the sequence: every attribute comes from a setAttribute of the trace, and every key of the trace and of the merged object is a key of the sequence.
- `spread_setAttr_reach` states `GoodKey` for every call of setAttribute in the trace. It holds for each application from any state (`apply_good`), so it is a case analysis of the branches of step 6 rather than an invariant of reachable states.
- `spread_type_first`: in an application to an `input` whose merged object has `type` and `value` keys, from any state, the operations are first operations for `type` only, then operations for other keys only ([[ref:attr.spread.input-type-first]]). This too is a property of each application.

### Not proved {#sec-annex-d-render-unify-not-proved}

- **The lowering as a whole.** No theorem is stated about `lowerFragU`: that it applies `cleanN` to every fragment with the context of [[ref:sec-cleanfragmentnodes]] (preserved white space, steps 4.a and 4.b, a `pre` parent), computes namespaces with `isSvgEl`, `fragNs` and `elemNs`, and lowers a conditional callee to an `#if` block is its definition; that the tree it produces satisfies [[ref:ns.children-svg]] and the other requirements on namespaces is checked by `#guard` and by the generated tests, not proved. The classification and the namespace functions have no theorem of their own beyond those of [[ref:sec-annex-d-render-bindings-events-ext-markup]].
- **The server and hydration.** The lowering of the SSR model (`SvelteSSR/Exe.lean`) still uses `Lower.lowerComponent`; the namespace and white space of server rendering are not connected to these models.
- **Spread attributes in `render`.** The core language has no spread attribute, so `render`, `mount` and `update` do not apply `Spread.apply`; the model of the element is separate and the executable runs it on its own (`render-unify`). Properties (6.g, 6.h, 6.j, 6.l), `autofocus`, the `input` and `option` special cases, `class` and `style` (6.b) and the `select` element of [[ref:html.select.spread]] are performed as operations but no theorem states their effect beyond the order of `type` and `value`; [[ref:attr.spread.input-clear]] and [[ref:attr.spread.boolean]] are not proved, and the reflection of properties in content attributes is not modelled. The content attribute of a key to which another key of the sequence normalizes (`Data-A` and `data-a` on an HTML element) has no theorem.
- **Not covered**, from the gaps of chapters 10, 14, 15 and 16: the deep read of action parameters; updates of the arguments of raw snippets and their HTML; rune declarators of declaration tags; `@html` content that is not plain text in the executable; bindings other than `bind:this` and `out:` transitions in the derived effect tree and steps 1 and 2 of MaybeScheduleIntro in it (they are in the machine of [[ref:sec-annex-d-render-motion]], `schedulesIntro`, not in the effect tree of [[ref:sec-annex-d-render-integration-directives]]); the order of binding listeners and event attributes; `styleDecls` in `render`; the events and updates of the instances, the props of dynamic components per instance, nested instances for context functions after the initialization, the lifecycle functions outside a component, context in deriveds, after `await` and in async mode; the head order, the title and the boundary functions in `render`; render tags whose callee is a member expression or another expression than a conditional expression of identifiers.

### The executable {#sec-annex-d-render-unify-executable}

The subcommand `render` lowers with `Unify.lowerComponent`. `svelte-model render-unify` reads an object with `family` `spread`, the facts of the element (`input`, `option`, `custom`) and the successive lists of attributes and spread properties, whose values are Strings, integers, Booleans, null, undefined and numbered functions (SameValue is equality; no key has a property setter and normalization is the identity); it writes, for each application, the content attributes of the element with ToString of their values, and the keys whose event handler the application applies.

### Generated tests {#sec-annex-d-render-unify-tests}

`node tools/gen-lean-render-unify-tests.js` (`--seed`, default 1, `--count`, default 10, `--out`, `--check`) writes 60 tests into `tests/suite/90-formal-render-unify/`. Each test mounts its component, clicks a button that assigns the state of the next step, and compares the canonical DOM of its `<output>` element (with the namespaces of the elements) and the identity of its elements with the model's, or, for `spread`, the attributes of the element. Each test cites the requirements its program exercises, computed from the program.

- **ws** (10): text, comments, expression tags and elements in `p`, `pre`, `div`, an SVG `g` and an SVG `text` element; modes `client` and `hydrate`. The requirements cited are those of the edges, of the boundaries with elements and expression tags, of white-space-only nodes between nodes, and of `pre` and its leading line feed; a program without white space to process cites [[ref:sec-cleanfragmentnodes]]; all cite [[ref:markup.whitespace.server]], which the hydrate mode checks.
- **wsgap** (10): text nodes separated by comments and white space, where the old lowering differed; modes `client` and `hydrate`. They cite [[ref:sec-cleanfragmentnodes]] and [[ref:markup.whitespace.server]] (the hydrate mode) only: what they decide is how step 5 reads the previous node (as step 5 left it), which no requirement states; step 5 of the clause now says so explicitly.
- **ns** (10): `a` and `title` elements in SVG content and through an `#if` block, and an `a` element at the root of a child component with and without SVG children; client mode, since the namespace that hydration gives to an element that the HTML parser places otherwise is implementation-defined.
- **opts** (10): a child component with `<svelte:options namespace="svg">`, with the namespace URI, without the option, or with `preserveWhitespace`; the `svelte:element` of its root takes the static namespace of the option; client mode.
- **rcall** (10): `{@render (c ? a : b)(x)}` and `{@render (c ? a : null)?.(x)}` with `c` taking truthy and falsy values; the content is kept while `c` selects the same snippet; modes `client` and `hydrate`.
- **spread** (10): `<div data-a="s0" {...obj}>` with five successive objects of `data-*` and `$$` keys with values of every kind, `onclick` and `on` handlers and an `ONCLICK` key; modes `client` and `hydrate`. Keys are their own normalization, so `On`, `ON` and `oN` (attributes named `on`) are not generated.

Against the reference implementation all 100 runs pass. `node tools/check-lean-tests.js --only render-unify` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-unify-simplifications}

- **Comments.** The compile option `preserveComments` is not read (comments are removed by step 1); the compile options `namespace` and `preserveWhitespace` are read from `<svelte:options>` only.
- **Classification.** `svelte:element` is classified by its static namespace in the walk of step 2.b of InferFragmentNamespace (`seClsOf`: a text `xmlns` attribute, else the `namespace` option, since the walk reaches only a `svelte:element` whose ancestors up to the parent of the fragment are blocks); elements outside foreign content ([[ref:sec-namespace-foreign-breakout]]) are not modelled, and the generated tests put no element inside an SVG `title`; ChildNamespace classifies an element by its classification even when ElementNamespace creates it in the HTML namespace (as before, [[ref:sec-annex-d-render-bindings-events-ext-not-proved]]); the content of `svelte:head` is an HTML fragment.
- **Conditional callees** have identifiers or `null`/`undefined` as branches; two different identifiers are assumed to be different snippets.
- **Spread attributes.** As in [[ref:sec-annex-d-render-bindings-events-ext-simplifications]] for the objects; the element is its content attributes and its properties as two maps, and setAttribute and removeAttribute change exactly the attribute of the name they are given. The DOM lowercases that name on an HTML element in an HTML document, which the model does not do: removeAttribute of a key `Data-A` (step 6.k removes the attribute named by the key, not by its normalization) removes `data-a` in the DOM and nothing in the model. Step 6.e follows [[ref:sec-event-spread]] for the key `on`, not the text of the step. `spread_attr_reach` is for plain keys to which no other key of the sequence normalizes. The executable has no property setters and its normalization is the identity, also for the `div` of the generated tests, whose keys are their own normalization.

## Bindings and events, integrated {#sec-annex-d-render-bindings-events-int}

Seven files of `SvelteRender` take up what [[ref:sec-annex-d-render-bindings-events-ext-not-proved]] leaves out for chapters 11, 12 and 16:

- one binding on the reactivity machine of Annex D.1, and the bound properties that `render` gives to `bind:value` and `bind:checked`;
- the media bindings `volume` and `playbackRate` after their setup;
- read-only bindings with events queued by the host, and `bind:focused` on a model of the focus of a document;
- the scroll bindings of `svelte:window` as a machine with timers and queued `scroll` events;
- the dispatch with `stopPropagation()` on every path;
- the replay of `load` and `error`.

Only the binding of [[ref:sec-annex-d-render-bindings-events-int-machine]] runs on the reactivity machine. The other models are separate step systems with their own reachable states (an inductive `…Reach` of the setup and any steps). In those systems, an assignment runs the binding effect at once, without a flush ([[ref:sec-annex-d-render-bindings-events-int-not-proved]]).

The results are of two kinds:

- **Invariants and whole-run properties.** These are the results that formalize the clauses. They are invariants of every reachable state of a step system, or properties of every run or of every dispatch path. They are listed first in each subsection.
- **Lemmas.** One-step facts about an arbitrary state, and facts that unfold a definition. They are used by the proofs and by the executable, and they formalize nothing by themselves. They are named as lemmas below.

JavaScript, the DOM, HTML, CSSOM View and ECMAScript are not formalized. Values are a parameter `V`, with the oracles of [[ref:sec-annex-d-render-bindings-events-ext]] (`BOracle` and `NOracle`) and their laws `BLaws` and `NLaws`, which are hypotheses, never axioms. What the host does is a parameter (`HostRO`, the `stops` of a dispatch, the clamping `cl` of `scrollTo`), except in the model of the focus of a document. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. The axiom audit is `SvelteRender/AxiomsBindEventsInt.lean`, with 83 theorems.

| File | Content |
|---|---|
| `SvelteRender/BindEventsIntMachine.lean` | A two-way binding on the reactivity machine (`MBind`, `MStep`, `MReach`). The binding effect is a render effect of the machine that reads the bound source, an input sets the source, and a flush of the machine runs the effect. The write of the element is applied after the flush (`elAfter`). Also the bound properties that `render` gives to `bind:value` and `bind:checked`. |
| `SvelteRender/BindEventsIntMedia.lean` | Read-only bindings with change events queued by the host (`QSt`, `QReach`). `bind:volume` and `bind:playbackRate` from the setup, with assignments, changes of the property, and queued `volumechange` and `ratechange` events (`NSt`, `nStep`, `NReach`). |
| `SvelteRender/BindEventsIntFocus.lean` | Read-only bindings with events dispatched by scripts (`QStepS`, `QReachS`). `bind:focused` of any number of elements on a model of the focus of a document (`FSt`, `fStep`, `FReach`). |
| `SvelteRender/BindEventsIntScroll.lean` | `bind:scrollX` and `bind:scrollY` of `svelte:window`, with time, the timer of the busy period and queued `scroll` events (`SSt`, `sStep`, `SReach`). |
| `SvelteRender/BindEventsIntDispatch.lean` | `domDispatch` with `stopPropagation()`, compared with the same dispatch without it (`noStop`), on every path. |
| `SvelteRender/BindEventsIntReplay.lean` | The recording, the hydration and the microtask of the replay of `load` and `error` (`RSt`, `rStep`, `rRun`). |
| `SvelteRender/BindEventsIntCommand.lean` | The subcommand `bind-events-int` ([[ref:sec-annex-d-render-bindings-events-int-executable]]). |
| `SvelteRender/AxiomsBindEventsInt.lean` | The axiom audit of the theorems of the seven files. |
| `tools/lean-render-bindings-events-int-run.lean` | The front end of the executable, used when `svelte-model` is older than the model files. |
| `tools/gen-lean-render-bindings-events-int-tests.js` | The test generator ([[ref:sec-annex-d-render-bindings-events-int-tests]]). |
| `tests/suite/90-formal-render-bindings-events-int/` | Its generated tests. |

### Bindings on the machine and on `render` {#sec-annex-d-render-bindings-events-int-machine}

`MBind` is a graph of the machine with a source `src` (the bound state) and a render effect `eff` that reads it (`Shape`), together with a two-way binding `B : TwoWay V E` of [[ref:sec-annex-d-render-bindings-events]]. A state is a state of the machine and an element. A step is one of:

- an assignment by the program (`set`);
- an input of the user: the element changes, and the listener sets the source to `B.read e` ([[ref:bind.runtime.update]]);
- a flush.

The element is outside the machine. After a flush, `elAfter` sets the element to `B.effect v`, where `v` is the value that the binding effect read, when the effect's recorded dependency (version and value) changed in that flush. Otherwise the element is unchanged. This detects that the effect ran; it is not a step of the machine.

`mreach_reachable` proves that the machine part of every reachable state is a `Reachable` state of Annex D.1. So every theorem of the machine holds for it, and the theorems below are those theorems applied to the binding.

```lean
theorem bind_input_schedules (M : MBind V E) (hg : M.g.Acyclic) (hrm : M.g.Std) {s : MSt V E}
    (h : MReach M s) (e : E) (hv : ¬ M.g.srcEquals M.src (M.B.read e) (s.st.src.val M.src) = true)
    (he : M.eff < M.g.nEff) (hl : s.st.live M.eff = true) (hh : M.eff ∉ s.st.held)
    (hd : ∃ d ∈ s.st.effDeps M.eff, d.sig = .src M.src) :
    (mStep M s (.user e)).st.effStatus M.eff ≠ .clean ∧ M.eff ∈ (mStep M s (.user e)).st.sched
```

Invariants:

- `mreach_reachable`: every reachable state of the composed system is reachable on the machine.
- `bind_input_schedules` ([[ref:bind.runtime.update]]): an input that changes the bound value marks the binding effect and schedules it. This is `propagation_effects` (Theorem E') of the machine.
- `bind_after_flush` ([[ref:bind.runtime.update]], [[ref:sec-reactivity-invariant-no-lost-updates]]): after a completed flush from a reachable state, the binding effect is clean, and the value it last read is the current bound value. This is `no_lost_updates` of the machine.

Lemmas:

- `bind_flush_shows`: when the flush ran the binding effect, the element is a fixed point of the binding effect for the current bound value, for every binding whose effect is idempotent (`TwoWay.Idem` after `bind_after_flush`). When the flush did not run it, the element is unchanged, which is the definition of `elAfter`.
- `bind_input_equal` ([[ref:sec-set]], [[ref:reactivity.inv.equality-cutoff]]): an input whose value the [[Equals]] of the source finds equal to the bound value changes no state of the machine. This is `set_equal` of the machine.
- `render_bind_value` and `render_bind_checked` ([[ref:bind.value.initial]], [[ref:bind.checked.initial]]): the bound property that `render` gives an element with `bind:value` or `bind:checked` (`bindString`, used by `attrStringV`) is the value that the binding effect of `textValue` or `checked` writes. This holds under `RBLaws`, which relates the operations of `RCtx` and `BOracle`. It is an agreement of two definitions.
- `pre_shape` and `lookup_find`.

### Media bindings and queued events {#sec-annex-d-render-bindings-events-int-media}

The host queues a change event when a property changes. A later task dispatches it, and the listener reads the property at that time. For a read-only binding, `HostRO` is a parameter that says which events a change fires. `Covers B H` states that every change of the converted value fires an event of the binding's table. `Covers` is a hypothesis: [[ref:sec-annex-d-render-bindings-events-int-focus]] discharges it for `bind:focused`, and no other host is modelled.

For `bind:volume` and `bind:playbackRate`, an assignment that changes the bound value runs the binding effect (`nEffect`) in the same step. The flush in which the effect runs is not modelled.

```lean
theorem ro_quiescent {P : Type} (B : ROBind P V) (H : HostRO P) (hi : B.initial = true)
    (hc : Covers B H) {st : QSt P V} (h : QReach B H st) (hq : st.queue = []) :
    st.bound = B.conv st.prop

theorem num_quiescent {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (rate : Bool)
    {st : NSt V N} (h : NReach O NO rate st) (hq : st.queued = 0) : NAgree NO st

theorem num_no_lost_assignment {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) (v : V) (n : N) (hv : NO.toNum v = some n) (hc : O.strictEq st.bound v = false)
    (k : Nat) :
    Holds NO n ((List.replicate k NStep.dispatch).foldl (nStep O NO) (nStep O NO st (.assign v)))
```

Invariants and run properties:

- `ro_queue_listened` and `ro_quiescent` ([[ref:bind.media.event-table]], [[ref:bind.readonly.initial]]): when no event is queued, the bound value of a read-only binding is the converted property. This holds for every host whose changes fire an event of the table.
- `num_inv` and `num_quiescent` ([[ref:bind.media.volume]], [[ref:bind.media.playback-rate]]): in every reachable state of `bind:volume` (from `volSetup`) and `bind:playbackRate` (from `rateSetup'`), ToNumber of the bound value is NaN or equal to the property, or a change event is queued.
- `num_no_lost_assignment`: after an assignment of a value whose ToNumber is `n` and that differs from the bound value, the property is `n`, and it stays `n` through any number of dispatched change events.

Lemmas (one step from any state):

- `num_dispatch_no_write`: a dispatched event makes no write (no echo).
- `num_dispatch_reads_now`: a dispatched event assigns the property as it is at that time.
- `rate_setup_number` and `volume_setup_nullish`: the setups.
- `q_assigns_only_listened`, `nAssign_ofNum_bound`, `nEffect_agree`, `nEffect_queued`, `nAssign_agree`, `nAssign_ofNum_agree`, `nAssign_inv`, `dispatch_holds`.

### `bind:focused` and the focus of a document {#sec-annex-d-render-bindings-events-int-focus}

`QStepS` adds to the steps of `QSt` the dispatch of an event by a script (`dispatchEvent`), which changes no property. `qs_queue_listened` and `qs_quiescent` are `ro_queue_listened` and `ro_quiescent` for these steps.

`FSt` is a document whose elements `0, 1, …` carry `bind:focused` (`roByName "focused"`, with the table `roEvents "focused"`). A step is `focus()` of an element, `blur()` of the active element, or an event of any type that a script dispatches on an element. The host is a model of the HTML focusing, unfocusing and focus update steps (an external standard), as a definition:

- `focus()` of an element that is not the active element: the active element, if any, stops being active and receives `blur`, then the element becomes active and receives `focus`;
- `focus()` of the active element does nothing;
- the events are fired synchronously, so each step ends with no queued event.

```lean
theorem focus_covers : Covers focusedB focusHost

theorem focused_agrees {st : FSt} (h : FReach st) (k : Nat) :
    (st.ins k).bound = decide (st.active = some k)
```

- `focus_covers` ([[ref:bind.focused]]): the event table of `bind:focused` covers this host, so `Covers` is discharged for it.
- `fInv_reach` and `focused_agrees` ([[ref:bind.focused]], [[ref:bind.readonly.initial]]): in every reachable state of the document, after any sequence of `focus()`, `blur()` and dispatched events, the value bound by the binding of each element is whether that element is the active element.
- Lemmas: `qInv_step`, `qStep_dispatch_queue`, `qDrain_spec`, `fSet_spec`, `fBlur_inv`.

### Scroll bindings {#sec-annex-d-render-bindings-events-int-scroll}

A step is one of:

- time advances, and the timer of the busy period clears the mark at its deadline;
- the user changes the position, which queues a `scroll` event;
- a queued `scroll` event is dispatched: the listener marks the window, restarts the timer and assigns the position;
- the program assigns the bound value: when the window is not marked, the binding effect calls `scrollTo` in the same step.

The position that `scrollTo` leaves is the host's: the parameter `cl` (CSSOM View clamps to the scrollable range). `sInv_reach` is the invariant of the timer in every reachable state: the window is marked exactly while the timer is pending, and its deadline is the last activity plus the busy period.

```lean
theorem scroll_quiet_write (busy : Nat) (cl : N → N) (hb : 0 < busy) (hb5 : busy ≤ 500) {st : SSt N}
    (h : SReach busy cl st) (n : N) (hn : some n ≠ st.bound) (hq : st.lastAct + 500 ≤ st.now) :
    (sStep busy cl st (.assign (some n))).scrolls = st.scrolls ++ [n] ∧
      (sStep busy cl st (.assign (some n))).pos = cl n
```

Invariants:

- `sInv_reach`: the invariant of the timer.
- `scroll_quiet_write` ([[ref:svelte-window.bind.scroll-write]]): for every busy period of at most 500 ms, an assignment of a new number at least 500 ms after the last activity calls `scrollTo` with it. That call (`scrolls`) is what the requirement asks for. The resulting position `cl n` is the host's.
- `scroll_bounded`: in every reachable state, the scrolls of the binding are at most the assignments that changed the bound value. No sequence of `scroll` events, timers and user scrolls makes the binding scroll.

Lemmas (one step from any state): `scroll_nullish` and `scroll_setup_none` ([[ref:svelte-window.bind.scroll-write]], [[ref:svelte-window.bind.scroll-initial]]), `scroll_event_reads_now` ([[ref:svelte-window.bind.scroll-event]]) and `scroll_listener_no_scroll`.

### Dispatch with `stopPropagation()` {#sec-annex-d-render-bindings-events-int-dispatch}

`Sim` relates a run of each operation of `domDispatch` with the environment `E` to the same run with `noStop E`, from the same state. One lemma per operation (`callH_sim` to `domDispatch_sim`) carries it through the whole dispatch. `upToStop E l` is `l` up to and including its first call of a handler that stops propagation. Each theorem below holds for every path: several delegation roots, nested applications, `body` as a mount target, native and managed listeners of both phases, `disabled` elements, and the global nodes.

```lean
theorem stop_prefix (E : DEnv V) (bubbles : Bool) :
    ((domDispatch E bubbles).log = (domDispatch (noStop E) bubbles).log ∧
        ∀ d ∈ (domDispatch E bubbles).log, E.stops d.h = false) ∨
    ∃ A c B B', (domDispatch E bubbles).log = A ++ c :: B ∧
      (domDispatch (noStop E) bubbles).log = A ++ c :: B' ∧ E.stops c.h = true ∧
      (∀ d ∈ A, E.stops d.h = false) ∧ ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture

theorem stop_delegs_prefix (E : DEnv V) :
    delegs (upToStop E (domDispatch E true).log) <+: dplan E

theorem stop_managed_skipped (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hk : c.kind = .delegated)
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    (∀ d ∈ (domDispatch E bubbles).log, d.kind = .managed → d.capture = false → d.node ≠ c.at_) ∧
      ∀ d ∈ B, d.kind = .native ∧ d.at_ = c.at_
```

- `stop_prefix` ([[ref:event.delegate.stop]]): the dispatch makes the calls of the dispatch without `stopPropagation()` up to and including the first handler that stops. After it, only listeners of the same node and phase run.
- `stop_delegs_prefix` and `stop_delegs_eq` ([[ref:event.delegate.path-order]], [[ref:event.delegate.nested-roots]], [[ref:event.delegate.stop]]): the delegated handlers that run up to it are a prefix of `dplan`, the handlers that the requirements call for. When the handler that stops is delegated, they are all the delegated handlers that run.
- `stop_managed_boundary` ([[ref:event.delegate.managed-boundary]], [[ref:event.delegate.same-node]]): up to that call, a bubble-phase managed listener runs after the delegated handlers whose boundary is at or below its node, and before those whose boundary is above it.
- `stop_managed_skipped` ([[ref:event.delegate.stop-managed]]): when the first handler that stops is a delegated handler with the boundary N, no bubble-phase managed listener of N is called in the whole dispatch, neither before it nor after it. After it, only native listeners of N run. `domDispatch_cleanM` is its invariant: `Clean` of [[ref:sec-annex-d-render-bindings-events]], strengthened.
- Lemmas: `callH_sim` to `domDispatch_sim`, `upToStop_spec`, `invoke_stoppedM`, `invokeNode_cleanM`, `delegated_not_capture`.

### Replay of `load` and `error` {#sec-annex-d-render-bindings-events-int-replay}

The state holds:

- the recording attributes and the recorded event (an identity and a type);
- whether the element is hydrated and whether it is connected;
- the queued microtask;
- the calls of the handlers, and the microtasks that ran, each with whether it dispatched its event.

Before hydration, an event of a replayed type (`replayedTypes`, [[ref:sec-event-replay]]) replaces the recorded one. Hydration removes the attributes and queues the recorded event. The microtask dispatches it again if the element is connected, with `domDispatch` on the one-node path of the element.

```lean
theorem replay_most_recent (R : RElem V) (stops : V → Bool) (pre post : List RStep)
    (h : NoHydrate pre) :
    (rRun R stops (pre ++ RStep.hydrate :: post)).handled.map (·.1) ++
        (rRun R stops (pre ++ RStep.hydrate :: post)).micro = (lastRec R pre).toList
```

Run properties:

- `replay_most_recent` and `replays_last` ([[ref:event.replay.most-recent]], [[ref:event.replay.dispatch]]): whatever happens after hydration, the only event that is or will be dispatched again is the most recent event of a replayed type fired before hydration.
- `no_attrs_after_hydration` ([[ref:event.replay.attributes-removed]], [[ref:event.replay.server]]): in every state, the recording attributes are those of the replayed types before hydration, and there are none after it.
- `before_hydration` and `after_hydration`: no handler runs before hydration; after it, every microtask of the replay has run or is still queued.

Lemmas:

- `replay_disconnected` ([[ref:event.replay.disconnected]]): one step of the microtask. It dispatches nothing when the element is disconnected, and dispatches the recorded event when the element is connected.
- `replay_calls_listeners`: the dispatch again calls the element's listeners of the type, capture first, then the others, as any dispatch does. The order of the listeners is an input, not a result.
- `before_hydration'`, `replays_sublist`, `listeners_fold`.

### Not proved {#sec-annex-d-render-bindings-events-int-not-proved}

- **Only one binding is on the reactivity machine.** `MBind` connects one binding effect of the shape of step 5 of [[ref:sec-bindvalue]] to the machine:
  - The element is outside the machine. Its write (`elAfter`) is applied after a flush, when the effect's recorded dependency changed; it is not a step of the effect.
  - The listener is a direct Set of one source. Binding accessors, function bindings, the Resync after a tick (step 2.d of [[ref:sec-bindvalue]]), and the number-like and date branches are not on the machine.
  - That the element shows the current bound value after every completed flush is not proved. `bind_flush_shows` covers only a flush that ran the binding effect. The general result would need the monotonicity of versions through the internals of `flush`, which the machine does not export.
- **The other models are not on the reactivity machine.** `nStep` (`volume`, `playbackRate`), `QSt` and the focus document, `sStep` (scroll) and `rStep` (replay) are separate step systems. They have no flush and no link to `Reachable`. An assignment runs the binding effect in the same step (`nAssign` runs `nEffect`, and `sStep .assign` runs `sEffect`). So the timing between an assignment and the flush in which the binding effect runs is not modelled for these bindings.
- **`render`.** It is connected only for `bind:value` and `bind:checked`, at the level of the bound property (`bindString`), not through `mount` and `update`.
- **Read-only event tables.** `ro_quiescent` holds for any table that covers the host's events. `Covers` is discharged only for `bind:focused` on the model of the focus of a document (`focus_covers`). The tables of the media, dimension, `svelte:window` and `svelte:document` bindings are checked by the generated tests, not proved. The `ranges` and `dim` families of the generated tests run the older models `roRun`, `bufStep` and `dimSets` of [[ref:sec-annex-d-render-bindings-events-ext]].
- **`stopImmediatePropagation()`.** The theorems of [[ref:sec-annex-d-render-bindings-events-int-dispatch]] are about `domDispatch`, in which a handler only sets the stop propagation flag (`stops`, which depends on the handler, not on the call). `stopImmediatePropagation()` is modelled only by `xDispatch` of [[ref:sec-annex-d-render-bindings-events-ext]] (`imm_last`), without `stop_prefix` and `stop_managed_skipped`.
- **Agreement with `dispatch` beyond one root.** The theorems compare `domDispatch` with and without `stopPropagation()`, and with the plan `dplan`. The agreement of the whole log, managed listeners included, with `dispatch` of [[ref:sec-annex-d-render-events]] is still `delegation_eq_dispatch`, for one root.
- **Events on components** ([[ref:sec-event-callback-props]]) are not modelled.

### The executable {#sec-annex-d-render-bindings-events-int-executable}

`svelte-model bind-events-int` reads an object, or an array of objects, with a `family`:

- `num`: `rate`, the initial bound value and property, and the steps `{"assign": v}` and `{"user": n}`. Each step is followed by the dispatch of the queued change events. Numbers are hundredths.
- `replay`: the tag, the flags `onload`, `onerror`, `spread` and `use`, the listeners, the events before hydration, whether the element is removed after hydration, and the events after the replay.
- `ranges`: `buffered`, `seekable` or `played`, with time range arrays.
- `focus`: the document of [[ref:sec-annex-d-render-bindings-events-int-focus]] with `n` elements and the steps `{"focus": i}`, `{"blur": true}` and `{"dispatch": i, "type": t}`.
- `focused`: the older one-step model, kept for compatibility.
- `dim`: a dimension binding with its box and steps.

`noracle_laws` proves that the executable's values satisfy `NLaws`. Its ToNumber of Strings covers the Strings of the generated tests (decimal numbers with at most two decimals, and Strings of letters), and it rejects other Strings.

### Generated tests {#sec-annex-d-render-bindings-events-int-tests}

`node tools/gen-lean-render-bindings-events-int-tests.js` (options `--seed`, default 1, `--count`, default 8, and `--out`) writes 32 tests into `tests/suite/90-formal-render-bindings-events-int/`. Each test checks observable behavior only, and none expects a runtime error, so each one checks its behavior at every conformance level. `node tools/check-lean-tests.js --only render-bindings-events-int` checks that they are up to date.

| Family | Tests | What it checks |
|---|---|---|
| `num` | 8 | `bind:volume` and `bind:playbackRate` with Numbers, Strings, `null` and `undefined`, assignments and changes of the property, waiting for the tasks of the change events. A NaN bound value is told apart from `null`. |
| `replay` | 8 | Hydrate only: an `img`, `embed` or `object` with `onload`, `onerror`, a spread attribute and `use:`, events with ids before hydration, the removal of the element, and events after the replay. The handlers called are compared per event, in the order of the events. The order of the listeners within one event is an input of the model, so it is not compared. |
| `ranges` | 6 | A TimeRanges getter installed by the test, events of the table and other events. |
| `focused` | 4 | Two inputs with `focus()`, `blur()` and dispatched events. The expected values come from `fStep`. |
| `dim` | 6 | `clientWidth`, `clientHeight`, `offsetHeight`, `contentRect`, `contentBoxSize` and `borderBoxSize`, with a mocked ResizeObserver and the destruction of the element. |

The harness reports every `error` event that reaches the window as an uncaught error. While events are dispatched on the element, the `replay` tests keep it connected inside a shadow tree, so that its `error` events (which do not bubble and are not composed) stop at the shadow root and reach only the element's own listeners. With an implementation that does not replay, all 8 `replay` tests fail at both the `language` and `reference` levels.

### Simplifications {#sec-annex-d-render-bindings-events-int-simplifications}

- **Machine.** The graph has one bound source and one binding effect of the shape of [[ref:sec-bindvalue]]. That the flush ran the binding effect is detected by a new recorded dependency (version and value) of the effect, and the element is written after the flush ([[ref:sec-annex-d-render-bindings-events-int-not-proved]]).
- **Separate step systems.** The media, read-only, focus, scroll and replay models are not on the reactivity machine. An assignment runs the binding effect at once.
- **Hosts.**
  - The events that a change of a property fires (`HostRO`) are a parameter, except for focus.
  - A change event is queued only when the property changes. A `volumechange` that a change of `muted` alone fires is not a step of the `volume` model; dispatching it would keep `NInv`.
  - The range of `volume` is not modelled. The DOM throws an IndexSizeError for values outside 0 to 1, so `NAgree` could not hold there. The generated tests assign only values in range.
  - The position after `scrollTo` is the parameter `cl`, not computed.
  - The focus model has one document, no focus of the viewport or of other areas, and no `focusin` or `focusout` events.
- **Time.** Time is in milliseconds, and timers run at a step that advances time. The busy period is a parameter; the theorems hold for every busy period of at most 500 ms.
- **Dispatch.** As in [[ref:sec-annex-d-render-bindings-events-ext-simplifications]]. The handlers that stop propagation are the parameter `stops`, and `stopImmediatePropagation()` is not in these theorems.
- **Replay.** One element, and the listeners after hydration are fixed. The generated tests fire before hydration only events of the replayed types, since the other ones are implementation-defined.

## Transitions of removable units on reachable states {#sec-annex-d-render-motion-int}

`SvelteRender/MotionIntBal.lean` and `SvelteRender/MotionIntReach.lean` prove that the accounting of PauseTransitions ([[ref:sec-pausetransitions]], [[ref:transition.outro.wait]]) holds on every state that the machine of [[ref:sec-annex-d-render-motion-units]] reaches, not only after single operations under hypotheses. `SvelteRender/MotionIntTree.lean` proves which units are in the tree of such a state, that is, which DOM nodes are in the document: a unit stays while its removal is pending, and a finished unit leaves at the step at which it finishes, or with its outro group. `SvelteRender/AxiomsMotionInt.lean` holds the axiom audit of every theorem of the three files.

### The invariant {#sec-annex-d-render-motion-int-invariant}

`Reach C S` holds for the state after `mount` (and `hydrate`) and for the states that any sequence of `flush`, `frame` and `resolve` reaches from it. A removal is live (`liveb`) when it has not been cancelled; `remL` is its counter, read as 0 once `done` has been called. `TInv S` is `Inv S (ownL S.tree)`, where `ownL` lists the managers of the tree, each with its owner: the removal of the nearest enclosing unit that is being removed ([[ref:sec-transition-scopes]]). Every manager of the tree is in the accounting, and no other manager is. `Inv` has a structural part (`Good` of [[ref:sec-annex-d-render-motion-units-theorems]]; the counterpart of a run was created before it and reports to no removal or is inactive, [[ref:sec-runtransition]]; an animation run has no manager, [[ref:sec-applyanimation]]; an [[OutroRun]] is a run) and, while the boundary has not failed, the accounting `Acc`:

- every live removal has `remL = cnt`: a pending removal counts its outstanding outros, and a completed one has none;
- the [[OutroRun]] of a manager that is outstanding for a live removal `q` belongs to a manager whose owner is `q`;
- a manager has one place, and managers exist.

`Dead S` says that once the boundary has failed no removal is live ([[ref:transition.fn.error]]). `Shape C S` says that, while the boundary has not failed, the tree has the shape of the template (`ConfL`, [[ref:sec-instantiatefragment]]): an element node for each element, a slot for each block, the content of each unit shaped as the content of its block, and exactly one element in a unit of a `<svelte:element>` ([[ref:sec-createsvelteelement]]).

`reach_all`: `Reach C S → (TInv S ∧ Dead S) ∧ Shape C S`, with `reach_inv` and `reach_shape` as its parts. The proof shows that every operation of the machine keeps the invariant, with the managers of the content it works on in a context `E`:

- PauseTransitions (`inv_pauseUnit`): the managers of the unit, whose owner was none, get the new removal as owner, and its counter is the number of entries of TransitionsOf whose TransitionOut leaves an outstanding outro (`OStep.fold`);
- ResumeTransitions (`inv_resumeUnit`) cancels the removal, so the owners go back to none, and TransitionIn of TransitionsOf (`inv_intros`) aborts or deactivates only [[OutroRun]] of managers owned by no live removal;
- destruction (`inv_destroyL`, [[ref:sec-destroyeffect]], [[ref:sec-stoptransitions]]) of content whose owner has no outstanding outro: StopTransitions aborts the runs of its managers, which then leave the accounting;
- the sweep (`inv_sweepL`, `tinv_sweep`, [[ref:sec-outros]]) destroys only finished units, whose removal has no outstanding outro;
- StartRun and FinishRun of a due run (`tinv_start`, `tinv_finish`, `tinv_settle`, [[ref:sec-startrun]], [[ref:sec-finishrun]]): the closure is called only on a pending removal with a positive counter, which the invariant gives;
- instantiation with its intros (`inst_facts`, `inv_create`, `conf_instL`, [[ref:sec-instantiatefragment]], [[ref:sec-maybescheduleintro]]) adds managers without runs and without owner, in the shape of the template;
- UpdateBranchSlot (`inv_slotUpd`, [[ref:sec-updatebranchslot]]), the update of a keyed each block with outro groups and AnimateEachUpdate (`inv_eachUpd`, `inv_applyAnimation`, [[ref:sec-createeachblock]], [[ref:sec-animateeachupdate]]), the update of a `<svelte:element>` (`inv_updDyn`, which uses the shape: the one element of the unit is updated, so no manager is dropped) and its replacement with another tag (`inv_destroyOn`), the update of content in document order (`inv_updL`, which also keeps `ConfL`), the failure of the boundary (`tinv_failCheck`), `later` content (`inv_resolveL`, [[ref:transition.intro.async]]), and the steps `flush`, `frame`, `resolve` and `mount` (`tinv_flush`, `tinv_frame`, `tinv_resolve`, `tinv_mount`, `shape_flush`, `shape_frame`, `shape_resolve`, `shape_mount`).

### The units of the tree {#sec-annex-d-render-motion-int-tree}

`remsL` lists the removals of the units of the tree that are being removed, and `blocksL` lists the blocks of the tree at any depth, each as the list of its units. `TRI S` says that the removals of the tree are distinct and live, and that every pending removal is one of them. `Swept S S.tree` says that no unit of the tree is one that the sweep destroys (`removable` is false for it in its block).

- `reach_tri`: `Reach C S → TRI S`. PauseTransitions adds its new removal to the tree, ResumeTransitions and destruction take removals out of the tree and cancel or keep them, the closure of PauseTransitions only completes removals (`Dec`), and the sweep destroys only finished units (`ri_*`, `tri_*`).
- `reach_swept`: `Reach C S → Swept S S.tree`. The sweep that ends every step keeps exactly the units that are not to be destroyed when it starts, with their state and group, and leaves no unit that it would destroy (`sweepU_spec`, `swept_sweepL`): the units of a block are swept against the state at the start of the block, which the destruction of other units does not change because the removals are distinct (`kids_disjoint`, `sweepL_frame`).

The theorems on reachable states:

- `reach_pending_in_tree`: the unit of every pending removal is in a block of the tree, in the state of being removed by it, and is not finished ([[ref:transition.outro.wait]]).
- `reach_outro_in_tree`: the unit of a removal that is not cancelled and that has an outstanding outro (active, not aborted, not finished) is in the tree. With `reach_outro_pending`, this is the "stays in the document until every outro started for it has finished" of [[ref:transition.outro.wait]] for the units of the machine.
- `reach_branch_gone`: a unit of the tree that is not in an outro group (a branch of an if block, of a key block or of a `<svelte:element>`) has not finished its removal ([[ref:sec-updatebranchslot]] step 4.b, [[ref:sec-outros]]). With `reach_finishRun_closure`, which says that `done` is called exactly at the FinishRun of the last outstanding outro, the unit is in the tree before that FinishRun and is not after the step that performs it.
- `reach_item_waits`: an item of the tree whose removal has finished is in an outro group with an item in the same block whose removal has not finished ([[ref:transition.outro.each-group]]). So the items of a group leave together, at the step in which the last of them finishes, and a group does not wait for another group.
- `reach_tree_live`: the removals of the tree are distinct and none is cancelled ([[ref:sec-resumetransitions]]).

### Theorems on the counters {#sec-annex-d-render-motion-int-theorems}

Each theorem is stated for a state of the invariant (`inv_…`), which also covers the intermediate states at which `settle` starts or finishes a run and sweeps, and for the reachable states (`reach_…`):

- `inv_counts`, `reach_counts`: while the boundary has not failed, every pending removal has `rem = cnt` ([[ref:sec-pausetransitions]], [[ref:transition.outro.wait]]). This is `pauseUnit_counts` as an invariant.
- `inv_done_quiet`, `reach_done_quiet`: a removal whose `done` was called and that was not cancelled has no outstanding outro.
- `reach_failed`: after a failure of the boundary every removal is cancelled ([[ref:transition.fn.error]]). The boundary fails only in TransitionIn or TransitionOut, inside a step whose `failCheck` cancels every removal; the content of the theorem is that no later step makes a cancelled removal live again. It is a small invariant.
- `inv_outro_pending`, `reach_outro_pending`: the removal that an outstanding outro reports to, unless cancelled, is pending with a positive counter.
- `inv_finishRun_closure`, `reach_finishRun_closure`: when an outstanding outro of a removal that is not cancelled finishes, `done` is called exactly when it was the last one, and otherwise the counter still equals the outstanding outros ([[ref:sec-finishrun]], [[ref:sec-transitionout]]). This is `finishRun_closure` without its hypotheses `Good`, `pendb` and `rem = cnt`.
- `inv_sweepU_group` is a lemma about one call of `sweepU` on an arbitrary list of units; the property of the tree is `reach_swept` and `reach_item_waits`.

### Generated tests {#sec-annex-d-render-motion-int-tests}

`node tools/gen-lean-render-motion-int-tests.js` (`--seed`, default 1, `--count`, default 20, `--model`, `--out`, `--check`) writes 50 tests into `tests/suite/90-formal-render-motion-int/`. They have the template, the model command (`svelte-model motion-units`) and the observations of [[ref:sec-annex-d-render-motion-units-tests]] (the elements in the document, the inert ones, those with transition styles and the fixed items after each step, and the log of each element), with a frame every 20 ms while removals are pending, so that the frame at which an element leaves the document is observed. The scenarios aim at the theorems above:

- 20 `wait`: an `#if`, `#key` or one-item keyed `#each` unit with several elements, some with outros of different durations, some with `in:` only and some without transitions, is removed, and sometimes selected again and removed again (`reach_outro_in_tree`, `reach_branch_gone`, [[ref:transition.outro.wait]]).
- 20 `group`: items of a keyed each block added at different times are removed by two updates, so that some items reverse an intro and others play a full outro; sometimes an item is selected again (`reach_item_waits`, [[ref:transition.outro.each-group]], [[ref:transition.outro.each-group-resume]]).
- 10 `nest`: an item of a keyed each block inside an element of an `#if` branch is removed, then the branch is removed while the item is in its outro, and sometimes selected again (`reach_pending_in_tree`, [[ref:transition.outro.local]], [[ref:transition.outro.global]]).

A test cites the requirements that the model's run of it exercises, computed as in [[ref:sec-annex-d-render-motion-units-tests]]. With the default options, all 50 tests pass against the reference implementation; seeds 2, 3 and 4 with 30 scenarios per family (75 tests each) also pass. `node tools/check-lean-tests.js --only render-motion-int` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-motion-int-simplifications}

- **The tree is the document.** The theorems are about the units of the tree of the machine; that a unit is in the tree exactly when its DOM nodes are in the document is the observation `present` of the executable, which the generated tests compare with the reference implementation, and is not a theorem.
- **States, not steps.** The theorems describe each reachable state. That a unit leaves at the step in which its last outro finishes follows from two facts about states (before that step its removal is pending and the unit is in the tree; after it the removal is finished and the unit is not), not from a theorem about the step itself.
- **TransitionsOf** may list a manager twice; the counter is the length of the list, as in [[ref:sec-annex-d-render-motion-units-theorems]].
- The model of the machine is the one of [[ref:sec-annex-d-render-motion-units-simplifications]]; nothing is added. Its update of a `<svelte:element>` unit keeps only the first node of the unit's content; `reach_shape` shows that on reachable states that content is exactly one element, so nothing is dropped.

### Not proved {#sec-annex-d-render-motion-int-not-proved}

- **Connection to the `#if` machine and to `update`.** No simulation theorem relates the units machine to the `#if` machine of [[ref:sec-annex-d-render-motion]] or to `render`, `mount` and `update` of [[ref:sec-annex-d-render-theorems]]; the theorems above are about the units machine alone.
- **Resumption of an item.** Now covered by [[ref:sec-annex-d-render-motion-live]]: a shown unit has no group (`reach_shown_no_group`, close to the definition of `resumeUnit`), and after an update a group none of whose items has an outro running has no item left (`flush_group_removed`).
- **Single features.** Deferred configurations, errors of transition functions, lazy function references and parameters, the teardown view of outros, AnimateEachUpdate, `experimental.async` content and nested calls of `mount` are steps that keep the invariant, but no theorem states their own observable behaviour (which configuration is called and when, which value a teardown reads, which items move and from which row, the value of IntrosEnabled).
- **Liveness.** Now covered by [[ref:sec-annex-d-render-motion-live]] on the units machine, for two frames at or after bounds that depend on the state (`reach_live`); nothing is claimed about frames of a fixed length.

## Compile options `namespace` and `preserveWhitespace` {#sec-annex-d-render-rows-options}

The lowering of `render` ([[ref:sec-annex-d-render-unify]]) reads `<svelte:options>` only. `SvelteRender/RowsOptions.lean` adds the compile options `namespace` and `preserveWhitespace` through ResolveComponentOptions ([[ref:sec-resolvecomponentoptions]] step 2): `recordOpts` reads the two fields of the options record with their presence ([[ref:sec-svelteoptionsrecord]]), `resolveRun co frag` takes the field of the record when present, else the compile option, else its default ([[ref:sec-compile-options-list]]), and `lowerComponentCo` is `lowerFragU`, the lowering of `render`, started from the root context of the resolved options. `SvelteRender/RowsOptionsLower.lean` proves the effect of the resolved options on the DOM that this lowering creates. `SvelteRender/AxiomsRowsOptions.lean` audits the 72 theorems of the two files, and `SvelteRender/RowsOptionsExamples.lean` runs `lowerComponentCo` on fixed inputs (`#guard`).

### Resolution {#sec-annex-d-render-rows-options-resolution}

- `resolveRun_default : resolveRun {} fragment = runOptions fragment` (by an invariant of the two folds, `agrees_foldl`), so `lowerComponentCo_default : lowerComponentCo {} comps renderCall fragment = lowerComponent comps renderCall fragment`: the lowering that `render` runs is the case of the default compile options.
- `resolveRun_ns_record`, `resolveRun_pw_record` ([[ref:options.combine.element-wins]]) and `resolveRun_ns_compile`, `resolveRun_pw_compile` ([[ref:options.namespace]], [[ref:options.preserve-whitespace]]) only restate `resolveRun`; they are not counted as formalizing these requirements.

### The created DOM {#sec-annex-d-render-rows-options-dom}

The theorems are proved on `lowerFragU` and the four functions it calls (`lowerSpecialsU`, `lowerDeclsU`, `lowerRunsU`, `lowerNodeU`), by induction on their bound (`lower_all`), with a Hoare triple over the monad of the lowering (`Tri`). They hold for the nodes that the lowering returns and for every snippet body it adds to the snippet table (the bodies of snippet blocks and the implicit `children` of components), from any initial table (the snippets of the components lowered before keep their bodies). The contexts of the nested fragments are those that the definitions compute (`FCtx.below`, `FCtx.resetC`, `FCtx.inside`, the context of `svelte:head`, and `{ f.resetC sns with seNs := sns }` for the content of `svelte:element`); no relation is written beside the lowering.

- `lowerCo_preserve` ([[ref:options.preserve-whitespace]], [[ref:markup.whitespace.preserve-option]]): when the resolved `preserveWhitespace` is true, every text of the created DOM, at any depth of elements, blocks and boundaries, is the data of a text node of the template as written, or that data without the leading line feed that [[ref:markup.whitespace.pre-newline]] removes in `pre` (`SrcText`). `lowerCo_preserve_compile` is the case of the compile option with no attribute, and `lower_preserve_render` the case of `<svelte:options preserveWhitespace>` in the lowering that `render` runs.
- `lowerCo_namespace` ([[ref:options.namespace]], [[ref:ns.option]], [[ref:sec-svelteelementnamespace]] steps 1 to 3): every `svelte:element` that the lowering creates outside the content of an element (at the root, below blocks and boundaries, and in every registered snippet body and component content) is created in the resolved namespace, unless its tag expression is that of a `svelte:element` of the template with an `xmlns` attribute (`XmlnsTag`). `lowerCo_namespace_compile` is the case of the compile option with no attribute, and `lower_namespace_render` the case of `<svelte:options namespace>` in the lowering that `render` runs.
- The `#guard` runs show that the theorems are not vacuous: with the default options the lowering trims the texts of `<p>  a   b  </p>{x}  c  ` (`"a   b"`, `"  c"`), with the compile option it keeps them (`"  a   b  "`, `"  c  "`), and `<svelte:options preserveWhitespace={false}>` wins over the compile option; the compile option `namespace: "svg"` makes a `svelte:element` below an if block SVG, unless `<svelte:options namespace="html">` or an `xmlns` attribute decides it.

### Not proved and not modelled {#sec-annex-d-render-rows-options-not-proved}

- The theorems are about the nodes that the lowering produces, which `mount` and `render` instantiate ([[ref:sec-annex-d-render-unify]]); that the instantiation keeps their texts and namespaces is not restated here.
- `XmlnsTag` identifies a `svelte:element` by its tag expression: when two `svelte:element` nodes of a template have the same tag expression and only one has an `xmlns` attribute, `lowerCo_namespace` says nothing about the other. The namespace of a `svelte:element` inside the content of an element, and of regular elements in a root fragment that no element decides ([[ref:options.namespace]], second sentence), are not stated on the output.
- The command `render` does not take compile options; `lowerComponentCo` runs in the command `render-options`, which has generated tests ([[ref:sec-annex-d-render-rows-options-command]]), but no theorem relates the DOM that it creates to the options.
- The other compile options that change the output (`css`, `dev`, `preserveComments`, `fragments`, `customElement`, `experimental.async`) are not connected to the lowering, and `runes` is read only by DetermineComponentMode ([[ref:sec-annex-d-static-model]]).

## Liveness of outros and resumed items {#sec-annex-d-render-motion-live}

`SvelteRender/MotionLive.lean`, `SvelteRender/MotionLiveInv.lean`, `SvelteRender/MotionLiveTree.lean` and `SvelteRender/MotionLiveReach.lean` prove, on the machine of removable units of [[ref:sec-annex-d-render-motion-units]] and its reachable states of [[ref:sec-annex-d-render-motion-int]], that every outro finishes, that an item selected again leaves its outro group, and that the rest of a group leaves in the update after which none of its items has an outro running. `SvelteRender/AxiomsMotionLive.lean` holds the axiom audit of their 123 theorems.

### Two frames finish every run {#sec-annex-d-render-motion-live-frames}

`wt` weighs a run: 2 while it waits for its delay ([[ref:sec-runtransition]] step 6), 1 while it plays ([[ref:sec-startrun]]), 0 once it has finished or been aborted ([[ref:sec-finishrun]], [[ref:sec-abortrun]]); `mu S` is the sum over the runs. `Evo y x` says that run `x` became `y`: an aborted run stays aborted, a waiting run keeps its due time until StartRun and a playing run keeps its timing until FinishRun. `REvo S S'` says that the runs of `S'` are those of `S`, each evolved.

- Every operation that `settle` and `frame` perform keeps `REvo`: StartRun, FinishRun with its closure, AbortRun, StopTransitions in destruction and the sweep ([[ref:sec-outros]]) (`finishRun_evo`, `startRun_evo`, `evo_destroyL`, `evo_sweepL`, `REvo.sweep`). Neither `settle` nor `frame` performs the failure check of a boundary ([[ref:transition.fn.error]]), which runs only at the end of a flush, a mount or a resolve, so no lemma about it is needed here.
- `settle_step`, `settle_done`: each step of `settle` lowers `mu` strictly, so with its fuel (`2 * runs.length + 2`) it ends with no run due at the time of the frame.
- `frame_nothing_due`: after `frame C S T`, a run that is not aborted and waits is due after `T`, and one that plays ends after `T`.
- `frame_starts_all`, `frame_finishes_all`, `two_frames_settle`: a frame at a time no earlier than every due time starts every waiting run; a later frame at a time no earlier than every end time finishes every playing run. Since the end time of a run started at `T1` is `T1` plus its duration, the second bound depends on `T1`:

```lean
theorem two_frames_settle (S : UState F) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      ∀ (r : Nat) (y : URun F), (frame C (frame C S T1) T2).runs[r]? = some y →
        y.aborted = true ∨ y.phase.isFin = true
```

Whether a single late enough frame finishes every run is not proved, although StartRun inside a frame starts a run at its due time: the duration of a run that reverses its counterpart is its configured duration times the distance from the counterpart's progress at the start time ([[ref:sec-startrun]] steps 3 and 4), that progress goes through an arbitrary easing function, and the counterpart may itself start within the same frame, so a bound on the end times needs a simulation of the frame. Two frames avoid it: the first fixes the timings, the second is chosen after them.

### Invariants for liveness {#sec-annex-d-render-motion-live-invariants}

`LInv S` is `POk S.pends ∧ gL S.tree`:

- `POk`: every removal with a counter of 0 has called `done` ([[ref:sec-pausetransitions]] steps 2 to 4: `done` is called at once when TransitionsOf is empty, and by the closure that takes the counter to 0).
- `gL`: every shown unit of the tree, at any depth, is in no outro group ([[ref:transition.outro.each-group-resume]]; [[ref:sec-createeachblock]], where ResumeTransitions of an item selected again clears its group).

`reach_linv : Reach C S → LInv S`. Every step keeps both: PauseTransitions and its closure (`pk_*`), ResumeTransitions (`pk_resumeUnit`), the update of the content in document order with UpdateBranchSlot and the update of a keyed each block with outro groups (`j_slotUpd`, `j_eachUpd`, `j_updL`, which also keep `ConfL`), instantiation (`g_instL`), the sweep (`g_sweep_both`), `settle`, `frame`, `flush`, `resolve` and `mount` (`linv_*`).

### Theorems on reachable states {#sec-annex-d-render-motion-live-theorems}

- `reach_pending_pos`: a pending removal has `rem ≥ 1`. `reach_pending_runs`: a pending removal has an outstanding outro (a run of TransitionOut that reports to it, active, not aborted and not finished, [[ref:transition.outro.wait]]).
- `reach_shown_no_group`: a shown unit of any block of the tree is in no outro group. `reach_group_leaving`: a unit of the tree in an outro group is being removed. The first sentence of [[ref:transition.outro.each-group-resume]] (the selected item leaves the group) is the definition of `resumeUnit`, which ResumeTransitions of a keyed each block performs ([[ref:sec-createeachblock]] step 3.d.v.2); `reach_shown_no_group` is its invariant form: no other step (UpdateBranchSlot, instantiation, the sweep, frames, `resolve`) shows a unit that is in a group.
- `reach_item_waits_leaving`: an item of the tree whose removal has finished is in an outro group with an item of the same block that is being removed by a pending removal. An item selected again is never waited for ([[ref:transition.outro.each-group]], [[ref:transition.outro.each-group-resume]]).
- `reach_group_running`: every outro group with an item in a block of the tree has an item in that block whose pending removal has an outro running.
- `flush_group_removed`, the second sentence of [[ref:transition.outro.each-group-resume]] as a property of the update: for every reachable state and every flush ([[ref:sec-flush]]), if after the flush no item of a group in a block of the tree has an outro running, then no item of that group is left in that block. When the flush selects again the only items of the group whose outros were running, they leave the group, and the items whose outros have finished are destroyed by that flush:

```lean
theorem flush_group_removed {S : UState F} (h : Reach C S) (writes : List (Nat × Val)) :
    ∀ blk ∈ blocksL (flush C S writes).tree, ∀ g,
      (∀ w ∈ blk, w.grp = some g → ∀ p, w.st = .leaving p →
        ∀ (r : Nat) (y : URun F), (flush C S writes).runs[r]? = some y → outb p y = false) →
      ∀ u ∈ blk, u.grp ≠ some g
```

The hypothesis is read in the state after the flush, so an outro that finishes during the flush (a run without delay and of duration 0) counts as not running.
- `reach_live` ([[ref:transition.outro.wait]], [[ref:sec-pausetransitions]], [[ref:sec-outros]]):

```lean
theorem reach_live {S : UState F} (h : Reach C S) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      (∀ (r : Nat) (y : URun F), (frame C (frame C S T1) T2).runs[r]? = some y →
        y.aborted = true ∨ y.phase.isFin = true) ∧
      (∀ q, pendb (frame C (frame C S T1) T2) q = false) ∧
      (∀ blk ∈ blocksL (frame C (frame C S T1) T2).tree, ∀ u ∈ blk, u.st = .on)
```

After two such frames every run has finished or been aborted, no removal is pending (by `reach_counts` the counter equals the outstanding outros, which are none, and by `reach_pending_pos` a pending counter is positive; after a failure, `reach_failed`), and no unit of the tree is being removed (such a unit would be finished, so by `reach_item_waits_leaving` it would wait for a pending removal). The states after the frames are reachable (`Reach.frame`), so the theorems of [[ref:sec-annex-d-render-motion-int]] apply to them.

### Generated tests {#sec-annex-d-render-motion-live-tests}

`node tools/gen-lean-render-motion-live-tests.js` (`--seed`, default 1, `--count`, default 20, `--model`, `--out`, `--check`) writes 60 tests into `tests/suite/90-formal-render-motion-live/`, with the template, model command and observations of [[ref:sec-annex-d-render-motion-int-tests]]:

- 20 `resume`: three to five items of a keyed each block, added at different times, lose two or more items in one update (an outro group), and some of these are selected again while the group is being removed, sometimes with another removal and sometimes removed again later (`reach_shown_no_group`, `reach_item_waits_leaving`, [[ref:transition.outro.each-group-resume]]). The rest of the group leaves at the frame at which its own last outro finishes.
- 20 `live`: three to six random updates of an `#if` with a nested keyed each block and of a `#key` block, separated by zero to three frames, then frames up to a late time (`reach_live`).
- 20 `rejoin` (`flush_group_removed`): an outro group whose items have outros of different lengths is run on the model until some of its items have finished and wait for the others; then one flush selects again every item of the group whose outro still runs, and the items that waited leave in that flush.

After the last update every scenario has frames every 20 ms for 320 ms and one 1000 ms later. The generator fails if the model's last observation has an inert element or a waiting item, or if the elements in the document are not exactly those of the content that the final values of the variables select (so no unit is being removed, which is the conclusion of `reach_live`), and, for `rejoin`, if an item that waited is still in the document after the flush (`flush_group_removed`). A test cites a requirement of resumption only when the model's observations show it: [[ref:transition.outro.resume]] when a flush keeps an inert element and makes it no longer inert; [[ref:each.keyed.resume-outro]], [[ref:if.update.resume-outro]] and [[ref:key.resume-outro]] when that flush writes the variable of the block that selects the unit again; [[ref:transition.outro.resume-removed]] when an element of the same unit whose removal started earlier stays inert; [[ref:transition.outro.each-group-resume]] when another item removed by the same write of the each block leaves while the selected item is shown. All 60 tests pass against the reference implementation, and so do seeds 2, 3, 4 and 5 with 30 scenarios per family (90 tests each). `node tools/check-lean-tests.js --only render-motion-live` checks that the suite is up to date.

### Simplifications {#sec-annex-d-render-motion-live-simplifications}

- **Two frames, late enough.** The theorem gives bounds `B1` and `B2` that depend on the state and on `T1`. It does not say that frames every 16 ms reach them, but any frame at or after the bound works. The single-frame form is not proved ([[ref:sec-annex-d-render-motion-live-frames]]).
- **The tree is the document.** As in [[ref:sec-annex-d-render-motion-int-simplifications]], "no unit of the tree is being removed" is about the tree of the machine. That the DOM matches the tree is checked by the executable and the generated tests only.
- **Async content.** The theorem covers the runs that exist. A `later` content (`resolve`, [[ref:transition.intro.async]]) that is shown after the frames creates new runs in a new step, after which the theorem applies again. A deferred configuration creates no runs after the frames: its call is queued as a microtask in the flush ([[ref:sec-runtransition]] step 2.b), and the model makes the call inside the flush.
- The model of the machine is that of [[ref:sec-annex-d-render-motion-units-simplifications]].

### Not proved {#sec-annex-d-render-motion-live-not-proved}

- **Connection to the `#if` machine and to `update`.** No simulation relates the units machine to the `#if` machine of [[ref:sec-annex-d-render-motion]] or to `render` and `update`. The two machines differ in representation: the `#if` machine creates no removal for content without transitions and removes it at once, it marks the last immediate outro as aborted, and it names elements by id instead of by instance. A simulation needs a relation that bridges these differences, and it is not attempted here. Every theorem of this clause is about the units machine.
- **The other items that row 13 tests only**: deferred configurations, errors of transition functions, lazy function references and parameters, the teardown view of outros, `experimental.async`, nested `mount` and AnimateEachUpdate have no theorem of their own here; the invariants of this clause hold through them, since they are steps of the same machine.
- **The units of row 21** ([[ref:sec-stdlib-motion]]): the gaps of that row are untouched.

## The instance tree on the reactivity machine and in `render` {#sec-annex-d-render-link}

The files `SvelteRender/Link*.lean` connect the instance tree of [[ref:sec-annex-d-render-components]] to the reactivity machine of Annex D.1 ([[ref:sec-annex-d-lean]]) and to `render`, and connect `render` to the head model of [[ref:sec-annex-d-render-components]] and to StyleDeclarations over the CSS tokenizer oracle ([[ref:sec-annex-d-render-integration-style]]). `SvelteRender/AxiomsLink.lean` lists every theorem of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]).

### The effect tree as a graph of the machine {#sec-annex-d-render-link-graph}

`rows` numbers the effects of an instance tree in tree order (pre-order) as records of the machine ([[ref:sec-reactivity-effect-records]]): effect 0 is the root effect ([[ref:sec-mount]]), a user effect (`onMount`, `onDestroy` and `$effect`, [[ref:sec-createusereffect]], [[ref:sec-onmount]], [[ref:sec-ondestroy]]) is a `user` effect, and a branch slot ([[ref:sec-createbranchslot]]) is a block effect whose only child is a branch effect, whose children are the effects of the branch. `$effect.pre` ([[ref:sec-createpreeffect]]) is not an effect of the graph: the instance tree logs it at initialization only. `graphOf` is the graph of the machine with these parents and kinds, a teardown for the user effects that have one ([[ref:lifecycle.onmount.cleanup]]), and functions that read no signal ([[ref:lifecycle.onmount.untracked]]). `children_root`, `children_block`, `children_branch` and `children_user` prove that the children that the machine computes from the parents ([[ref:sec-destroyeffectchildren]]) are the effects of the instance tree, in the same order. `graphOf_acyclic` and `graphOf_std` prove that the graph meets the hypotheses of the invariants of Annex D.1, so `link_inv` gives the invariants `InvH` of `reachable_inv` in every reachable state of the machine for an instance tree; `lifecycle` and the theorems derived from it need no hypothesis on the graph.

### Theorems {#sec-annex-d-render-link-theorems}

The first group starts from one state: the state after the first flush of a mount (`Mounted`).

- `machine_mount`: for every template, every assignment of keys and every initial value of the sources, the machine started in its initial state for `graphOf (rows (mount σ …).2)` and flushed with a round limit of at least 2 ([[ref:sec-flush]]) completes the flush in a reachable state in which every effect of the tree exists and is clean (`Mounted`), and the callbacks that its runs log ([[ref:sec-runusereffects]]) are exactly those of the first flush of the instance tree (`flushL`), in the same order. `machine_mount_order`: that order is post-order of the instances ([[ref:lifecycle.onmount.order]], [[ref:component.instance.effects-order]]). The two sources of the order are separate: the machine runs the user effects in tree order, and the instance tree places the effects of the template of an instance before its own deferred user effects (`inst`, step 3 of [[ref:sec-createusereffect]] and the paragraph after it), from which `mount_runs_order` of [[ref:sec-annex-d-render-components]] derives post-order. The theorem composes the two.
- `machine_unmount`: in that state, DestroyEffect of the root effect ([[ref:sec-unmount]], [[ref:sec-destroyeffect]]) leaves a reachable state in which no effect of the tree exists, and the teardowns that it runs are exactly those that `unmount` of the instance tree runs after removing the DOM, in the same order ([[ref:lifecycle.ondestroy.order]]).
- `machine_branch`: in that state, for every branch slot of the tree, DestroyEffect of its branch effect destroys exactly the branch and its content, leaves the [[Destroyed]] and [[Teardown]] of every other effect as they were, and runs the teardowns that the instance tree runs when it destroys the branch (step 4 of [[ref:sec-updatebranchslot]]), in the same order.

The second group holds in every reachable state of the machine for the graph of a tree in which every effect that exists holds the teardown of its run (`Settled`; true after the first flush of a mount and kept by DestroyEffect). The proofs use two invariants of reachable states of Annex D.1: a destroyed effect holds no teardown (`destroyed_no_teardown`), and the children of a destroyed effect are destroyed (`destroyed_children`).

- `destroyD`, `machine_destroy`: DestroyEffect from outside a flush of the root effect, of any effect of the tree or of any branch effect (`Node`) destroys exactly its subtree, keeps the other effects, runs the teardowns of the user effects of the subtree that still existed, in tree order ([[ref:sec-destroyeffect]], [[ref:sec-destroyeffectchildren]]: a child destroyed before is skipped), and leaves a reachable settled state.
- `machine_destroys`: for every sequence of such operations, the teardowns that run, followed by those still to run, are a permutation of those that were to run ([[ref:reactivity.inv.teardown-once]]).
- `machine_lifetime`: after `mount` and `flushSync()` on the machine, any sequence of DestroyEffect of effects and branches of the tree followed by `unmount` leaves a reachable state in which no effect of the tree exists, and runs every teardown of the instance tree exactly once (a permutation of `tdL (flushL _).2`; [[ref:lifecycle.ondestroy]], [[ref:lifecycle.onmount.cleanup]]), whatever was destroyed before.

Updates are not operations of the machine (see [[ref:sec-annex-d-render-link-not-proved]]):

- `step_runs_machine`: in every state of a run of the instance tree (`Reach`), the callbacks that a step to the keys `σ'` runs are a sublist of the callbacks that the machine runs when it mounts and flushes the tree of `σ'` from its initial state, so they are in the tree order of the machine. This is an order statement against a separate mount, not a state of the machine after the update.

The connection to `render`:

- `machine_render_mount`, `machine_render_step`, `machine_render_unmount`: for every program that defines the components of the translation `tr` of [[ref:sec-annex-d-render-integration]] and every evaluation in which the tests of the slots select the keys, `render` succeeds, and every callback that the machine runs after a mount, every callback of a step to `σ'`, and every teardown of `unmount` on the machine is that of an instance whose marker is in the DOM that `render` gives for the current keys (for `unmount`, the DOM that it removes) ([[ref:component.instance.in-place]]). They compose `machine_mount`, `step_runs_machine` and `machine_unmount` with `render_marks` and `reach_users_dom` of [[ref:sec-annex-d-render-integration]].
- `render_head` and `render_title`: `trHE` and `compBody` translate a template of the head model to the core language of `render` by hand, each component with its `svelte:head` elements first as pseudo-elements. This is the placement of `Lower.lowerFrag` (`decls ++ specials ++ body`, [[ref:sec-annex-d-render-core]]), but no theorem proves that the translation is the lowering of a Svelte template, so the hoisting of [[ref:svelte-head.hoisted]] is an input of the translation, as it is of `instHeads`. For every program that defines the components of the translation and every evaluation, `render` succeeds, the content of the `svelte:head` elements of its DOM in document order (`headL`) is the content of `document.head` after the InstantiateHead calls in the order of instantiation (`headAfter [] (instHeads h)`, [[ref:svelte-head.client.insert]], [[ref:svelte-head.client.order]]), and the text of the last title element is `lastTitle` of that content ([[ref:svelte-head.title.client-several]]). What is proved is that `render` keeps the document order of head content through nested components.
- `attrsOf_reserved`, `styleState_reserved`, `styleState_set`, `foldlM_styleDirs`: for the attributes of an element with `style:` directives, the directives that `render` collects (`attrStep`) are those of the element in source order, and in the style state of the element data that `render` computes, every declaration of a property that a directive names comes from a directive whose value is not absent, and every such directive gives its declaration ([[ref:style.precedence]], [[ref:style.set]], [[ref:style.absent]], [[ref:style.important]]). This is a property of the computation of `render`, without an oracle.
- `styleState_styleDecls`, `attrsOf_styleDecls`: for such an element whose `style` attribute the CSS tokenizer oracle reads as the declaration splitter of `render` does (`Agrees`), the style state is that of `styleDecls` ([[ref:sec-styledeclarations]]). `styleState_styleDecls` is close to a restatement: `styleState` and `styleDecls` have the same structure, and `Agrees` is the agreement of the two parsers on the base.

### Generated tests {#sec-annex-d-render-link-tests}

`tools/gen-lean-render-link-tests.js` writes `tests/suite/90-formal-render-link` with the programs of `tools/gen-lean-components-tests.js` (a seed of its own) and the expected output of `svelte-model render-link`: the callbacks of the mount are those that the machine runs; the teardowns of each step are checked against those that DestroyEffect of the branch effects of the switched slots runs, one after the other, on the machine mounted for the keys before the step; and the teardowns of the last phase are those that DestroyEffect of the root effect runs on the machine for the keys of the last step (by `unmount_spec`, the same for every state of a run). The command refuses an input on which the machine and the instance tree disagree. In the head tests, the content of the head and the title are computed with `render` and the tiny oracle from the translation `compBody` and checked against the head model. By the theorems, the expected output is the one that `render-components` gives for the same programs: the tests check svelte against outputs computed on the machine and by `render`, not a different expectation. Tests in which the machine computes nothing (no callback after the mount, or no teardown after it) and head tests without head content are not written.

### Simplifications {#sec-annex-d-render-link-simplifications}

- The functions of the effects read no signal, the assumption of [[ref:sec-annex-d-render-components]]; the machine therefore never re-runs a user effect, and the round limit of the flush is any number from 2.
- The effect tree has the effects of the instance tree only: no render effects, template effects or effects of directives. `$effect.pre` effects are not in it.
- A branch slot always has a branch effect, also when its key selects no alternative (an `{#if}` without `{:else}` whose test is falsy, a nullish dynamic component). Step 3 of [[ref:sec-updatebranchslot]] creates a branch effect only when the selected render is not empty. An empty branch effect has no children and no teardown, so no event of the model depends on it, but `children_block` claims a branch child for every block effect, which is not the case in the specification for such a slot.
- The style agreement is a hypothesis per base string. For the empty string it is `parseDecls "" = []`, which holds but which the kernel does not compute (`String.splitOn`), so it is part of the hypothesis.

### Not proved {#sec-annex-d-render-link-not-proved}

- Updates are not run on the machine. The effect tree of the machine is static: a run of an effect creates all its children, so creating a new branch during an update is not an operation of the machine. The destruction of branches is on the machine (`machine_branch`, `machine_destroys`); the creation and the run order of the effects of an update are only compared with a separate mount (`step_runs_machine`).
- The theorems that hold beyond the state after the first flush cover DestroyEffect only. That Set, Get, flushes, PauseEffect and ResumeEffect keep `Settled` is proved in [[ref:sec-annex-d-render-rows-1016-quiet-states]] (`machine_ops_settled`, `machine_ops_lifetime`), but only on `graphOf`, whose effects read no signal, where Set, Get and a flush cannot touch the tree. With user effects that read signals, [[ref:sec-annex-d-render-rows-1016-deps]] proves that every effect of the tree that has run holds its teardown in every state; the lifetime theorems (`destroyD`, `machine_destroys`) are not proved for that graph. CreateEffect of a top-level effect and SuspendOwnedEffects are not covered (`suspend_unsettles`).
- Context reads and `init` events of the instance scripts are not events of the machine.
- The effect tree of all directives is still not connected. That covers bindings other than `bind:this`, `out:` transitions and steps 1 and 2 of MaybeScheduleIntro, as in [[ref:sec-annex-d-render-integration-not-proved]].
- The reset, `onerror` and `transformError` of boundaries are not connected to the boundary case of `render`.
- The head translation is a hand translation (`compBody`), not `lowerFrag`.
- `render` still uses the `;` splitter. The agreement with `styleDecls` holds only for elements with style directives whose base the tokenizer reads alike. Without directives, `render` keeps the declarations of the attribute as they are.

## Bindings and events on the reactivity machine and on every path {#sec-annex-d-render-rows-1112}

The files `SvelteRender/Rows1112*.lean` put the binding effects of chapter 11 on the reactivity machine of Annex D.1 ([[ref:sec-annex-d-lean]]) as steps, put read-only bindings on it, check the event tables of read-only bindings against readings of the external standards ([[ref:sec-annex-d-render-bindings-events-int-media]]), and extend the theorems on the dispatch of chapter 12 to nested applications, to `stopImmediatePropagation()` and to components. `SvelteRender/AxiomsRows1112.lean` lists every theorem of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]).

### A preservation frame for the machine {#sec-annex-d-render-rows-1112-frame}

`SvelteRender/Rows1112Frame.lean` proves, once for every operation of the machine (the runs of effects, flushes with their three outcomes, DestroyEffect, the creation of a top effect, pause, resume, suspension, the resumption of owned effects, and a Get outside any reaction, gathered as `MOp`), that a property `P` of the sources and of the dependencies of one effect `x` that holds before is kept (`DOk`, `dok_flushOk`, `dok_flushDepth`, `dok_flushError`, `dok_mOp`), when no effect has a teardown, `P` survives the loss of the dependencies, and every run of an effect from a state where `P` holds leaves `P` (sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-destroyeffect). `runEff_src_other` and `runEff_effDeps_other` give the frames of a run: an effect whose program does not write a source leaves it as it is, and a run leaves the dependencies of the other effects. These are lemmas; they formalize nothing by themselves.

### Two-way bindings as steps of the machine {#sec-annex-d-render-rows-1112-bind}

`SvelteRender/Rows1112Bind.lean` makes the binding effect of a two-way binding an effect of the machine (`bindEff`): it reads the bound value with Get (tracked, step 5.b of [[ref:sec-bindvalue]]), reads inside `untrack` ([[ref:sec-untrack]]) a cell that is on while the input is focused in a batch in which the binding's listener assigned the bound value ([[ref:bind.value.focused-deferred]]) and then returns, reads the element property inside `untrack`, and when the property is not already what the binding effect `TwoWay.effect` gives (step 5.e: the strict inequality, the number-like branch of step 5.c, the date branch of step 5.d), writes the property with Set inside its run. Setting the property runs the value sanitization algorithm of HTML, an oracle `san` of the host (a text input strips line breaks, a number input turns a String that is not a number into the empty String), so the element cell holds sanitized values. The element property and the focus cell are cells of the machine that only the binding effect and the host write. Around the machine, the composed system (`BStep`, `BReach`) has the assignments of the program (one of the bound value turns the focus cell off), the user's changes (focused or not) with the listener's [[Set]] and the scheduling of Resync after the next tick (step 2.d, [[ref:bind.value.resync]]), host changes with their queued events and the dispatch of those events, the Resync step (step 1 of [[ref:sec-bindvalue]], after the flush of its batch), flushes ([[ref:sec-flush]]), which end the batch, and the other operations of the machine (`MOp`: the effects of blocks, transitions and async work created, destroyed, paused, resumed and suspended). The accessors are `get` and `put`: assignment bindings and function bindings with a getter and a setter over one state, a setter that rejects a value being `put = none` ([[ref:bind.runtime.function]]).

- `binv_reach`: in every reachable state, the element holds a sanitized value, and for the dependency of the binding effect on the bound state that is current, the element is a fixed point of the binding effect for that value, or the last pending Resync will make it one, or a host event is queued; while the focus cell is on, the latter holds.
- `bind_shows_after_flush` ([[ref:bind.runtime.update]], [[ref:bind.value.initial]], [[ref:bind.value.resync]], [[ref:bind.checked.initial]], [[ref:bind.property.bidirectional]], [[ref:bind.media.volume]]): with no event queued and no Resync pending, after a completed flush in which the binding effect is live, not inert, not dropped and did not throw, setting the property to what the binding effect gives for the current bound value leaves it as it is (`Shows`).
- `focused_flush_keeps_el` ([[ref:bind.value.focused-deferred]]): in a reachable state in which the input is focused in the batch of its listener, a flush, whatever its outcome, leaves the value property as it is; `user_focused_on` shows that such states are reached, and `prog_focused_off` that an assignment of the bound value by the program ends them, so that the next flush writes the element ([[ref:bind.value.focused-programmatic]]).
- Instances: `text_shows_after_flush` (text inputs and textareas, assignment and function bindings: the value property is the sanitized String of the bound value, or `""` when it is nullish), `number_shows_after_flush` (number-like inputs: the bound value is ToBoundNumber of the value property, or strictly equal to it, or the value property is the sanitized String of the bound value; [[ref:bind.value.number]], [[ref:bind.value.number-same]]), `num_shows_after_flush` (`bind:volume` and `bind:playbackRate`: ToNumber of the bound value is NaN or equal to the property; [[ref:bind.media.volume]], [[ref:bind.media.playback-rate]]), `checked_shows_after_flush` (`bind:checked`, `bind:open`, `bind:indeterminate`, when the [[Equals]] of the bound state is strict equality), and `dateMB_laws` (the date branch, [[ref:bind.value.date-partial]]). The laws of each instance are proved from the laws of the value oracle (`BLaws`, `NLaws`) and the idempotence of `san`.
- `textCells_wf` shows that the hypotheses `MB.WF`, `Acyclic` and `Std` are met by a graph with a text input's binding effect, for any idempotent sanitization.

### Read-only bindings on the machine {#sec-annex-d-render-rows-1112-readonly}

`SvelteRender/Rows1112ReadOnly.lean` makes the bound value of a read-only binding a source of the machine: the listener performs [[Set]] of the converted property, the program runs on the machine (with `MOp`), and the host (`HostRO`) queues the events of each change of the property.

- `ro_machine_inv`: in every reachable state, the bound value is the converted property (up to [[Equals]]), or an event that the binding listens to is queued. `ro_machine_quiescent` ([[ref:bind.readonly.initial]], [[ref:bind.media.event-table]], [[ref:bind.property.readonly]]): with no such event queued, the bound value is the converted property. `ro_machine_readers` ([[ref:sec-reactivity-invariant-no-lost-updates]]): after a completed flush with no such event queued, every effect that read the bound value read the converted property. `focused_machine_quiescent` applies this to `bind:focused` on the focus host of [[ref:sec-annex-d-render-bindings-events-int-focus]]. All of these assume `Covers`: every change of the property fires an event of the table.
- `ro_machine_stale` ([[ref:bind.media.event-table]]): a change that fires no event of the table leaves the machine, and so the bound value, as it was once its events are dispatched.
- Transitions of the external standards that fire no event of the table (`Uncovered`, readings of HTML cited at each definition): reloading a media element sets `duration` to NaN without `durationchange` (`duration_reload_uncovered`), sets `seeking` to false without `seeked` (`seeking_reload_uncovered`), and makes `videoWidth` and `videoHeight` 0 without `resize` (`videoSize_reload_uncovered`); adding or removing `loop` at the end flips `ended` without an event (`ended_loop_uncovered`); removing the focused element changes `document.activeElement` without `focusout` (`activeElement_removal_uncovered`); an image that becomes broken fires `error`, not `load` (`naturalWidth_not_covers`); the ready state of a paused media element drops from HAVE_FUTURE_DATA to HAVE_CURRENT_DATA, or rises to HAVE_CURRENT_DATA a second time, without an event (`readyState_not_covers`). In these transitions the bound value goes stale. They are gaps in the event tables, not contradictions of a requirement.
- `windowSize_covers`, `online_covers`, `fullscreen_covers`, `pointerLock_covers` and `visibility_covers` check the event table against host models that fire, for every change, the event that the external standard names for it. The host models are assumptions, so these are table checks, not proofs about the external standards.

### Events: nested applications, `stopImmediatePropagation()` and components {#sec-annex-d-render-rows-1112-events}

- `nested_eq_dispatch` (`SvelteRender/Rows1112Roots.lean`; [[ref:event.delegate.nested-roots]], [[ref:event.delegate.path-order]], [[ref:event.delegate.stop]], [[ref:event.special.after-delegated]]): for a bubbling event of a delegated type without capture listeners dispatched on an element of nested applications (each element flagged when it is the mount target of an application mounted inside it, `nestPath`), whose elements have at most one event attribute for the type and no `disabled` property, the handlers that the DOM dispatch calls, with the delegation root of every application and of the document and the managed listeners of `svelte:body`, `svelte:document` and `svelte:window`, are exactly those of `dispatch` ([[ref:sec-annex-d-render-events]]) along the elements followed by `body`, `document` and `window`, `stopPropagation()` included. With no flag set, `nestPath` is the path of `delegation_eq_dispatch`.
- `imm_stop_prefix` (`SvelteRender/Rows1112Imm.lean`; [[ref:event.delegate.stop]], [[ref:sec-event-delegation]]): when either no handler throws or no node has a bubble-phase managed listener of the type, the calls of the extended dispatch ([[ref:sec-annex-d-render-bindings-events-ext]]) are those of the dispatch without stops, or there is a first call `c` of a handler that calls `stopPropagation()` or `stopImmediatePropagation()`: the calls before it are those of the dispatch without stops, the calls after it are listeners of its node and phase, and there are none after it when it called `stopImmediatePropagation()`. It rests on `xDispatch_sim`: the extended dispatch makes the calls of `domDispatch` of `immEnv` (in which `stopImmediatePropagation()` counts as `stopPropagation()`) until a listener whose handler stopped immediate propagation returns, and none after it.
- `listener_provenance` (`SvelteRender/Rows1112Comp.lean`; [[ref:sec-event-attributes]], [[ref:event.handler.nullish]]): every listener of every element of the forest that `render` gives is the value, not nullish, of the expression of an event attribute of an element or `svelte:element` of the fragment or of the body of a component or snippet of the program. `comp_listeners_from_bodies` ([[ref:event.component.prop]], [[ref:component.props.names]]): the attributes of a component element, `on`-prefixed or not, are not event attributes, so they add no listener by themselves.
- `comp_unused_prop_no_listener` (`SvelteRender/Rows1112CompScope.lean`; [[ref:event.component.no-listener]], [[ref:sec-component-instantiation]]): the scopes that `render` builds are tracked (`fragScope`, `itemScope`, the clauses of await blocks, `snippetScope`, `propScope`) with a taint `T` of the values from which a function `f` is reachable and the names `U` of the props that may hold it (`CE`). When a component instance receives `f` only through props whose names are in `U` or that it does not declare, and its template and the components and snippets of the program evaluate only expressions that do not use those props (`Ok`, `NOk`, `POk`), no listener of the forest it renders is tainted, so `f` is the listener of no element. The hypotheses on evaluation (`Local`: an `Ok` expression evaluated in a `CE` scope gives an untainted value, and so do pattern binding, collections and settled promises of untainted values) are properties of ECMAScript evaluation assumed of the oracle, not axioms. `comp_unused_prop_example` meets all hypotheses with a component that declares `onclick` without using it and has an event attribute with a variable handler, and computes its rendered forest.

### Generated tests {#sec-annex-d-render-rows-1112-tests}

`tools/gen-lean-render-rows-1112-tests.js` writes `tests/suite/90-formal-render-rows-1112`:

- `nested-NNN` (a component mounted from an attachment inside an element of another, with `onclick` attributes on both and on the special elements: the handlers called by a click) and `imm-NNN` (event attributes, listeners added with `addEventListener` on the elements and on the mount target after `mount`, `stopPropagation()` and `stopImmediatePropagation()`: the handlers called). Their expected values are computed by running `domDispatch` on `nestPath` and `xDispatch` through `lake env lean`.
- `bind-NNN` (`bind:value` of a text or number input with a function binding whose setter transforms or rejects the value: the bound value and the value property after the setup and after each `input` event and a tick, and the setter's arguments). Their expected values are computed in JavaScript from the conclusions of `text_shows_after_flush` and `number_shows_after_flush`; Lean is not run for them.
- `san-NNN` (a text input bound to a String with line breaks, a number input bound to a String that is not a number), `focus-NNN` (a focused text input with a setter that transforms the value: after the flush of the input's batch and after the tick) and `comp-NNN` (`on`-prefixed props of components: declared and unused, used, a text value, undeclared). Their expected values are written by hand from the conclusions of `text_shows_after_flush`, `number_shows_after_flush`, `focused_flush_keeps_el`, `bind_shows_after_flush`, `comp_unused_prop_no_listener` and `comp_listeners_from_bodies`.

### Simplifications {#sec-annex-d-render-rows-1112-simplifications}

- The graph of the machine has no teardowns, no effect other than the binding effect writes the bound state, the element cell or the focus cell of a two-way binding, and no effect writes the bound value of a read-only binding: the program's assignments are steps of the composed system, not writes inside effects.
- A getter and a setter are pure functions of one source and of the value written.
- [[ref:bind.value.focused-deferred]] is modelled with one batch per flush: the focus cell is set when a focused input's listener runs and cleared when the program assigns the bound value or the flush ends. Batches deferred by asynchronous work ([[ref:sec-async-batches]]) are not modelled, and the focus is taken at the time of the input event, not when the binding effect runs.
- The value sanitization of the host is an oracle `san`, assumed idempotent; the user's and the host's values are sanitized. The selection of the input is not modelled.
- The range of `volume` is not modelled; numbers and dates are values of the oracles `BOracle` and `NOracle`, as in [[ref:sec-annex-d-render-bindings-events-int]].
- The transitions and hosts of the read-only bindings are readings of the external standards, not formalizations of them; jsdom implements neither media loading nor the loading of images, so the media and image readings are not tested.
- `comp_unused_prop_no_listener` does not follow thrown values (no boundary with a `failed` snippet in the rendered program), and the script environment of each component is part of the evaluation oracle, so `Ok` must exclude expressions that reach `f` through it.

### Not proved {#sec-annex-d-render-rows-1112-not-proved}

- `render`, `mount` and `update` are not connected to the binding effects of this clause: the theorems are about the machine and its composed system, and `render` gives only the bound property ([[ref:sec-annex-d-render-bindings-events-int-not-proved]]).
- The element is proved to show the bound value only after a completed flush that ran the binding effect, with no event queued and no Resync pending, not at every point of a flush.
- `bind:group`, `bind:value` of `select` (with [[ref:bind.select.focused-deferred]]), `bind:textContent`, `bind:innerHTML`, `bind:innerText`, `bind:currentTime`, `bind:paused`, `bind:muted` and `bind:files` are not put on the machine.
- `Covers` is not discharged for `currentTime`, `paused`, `buffered`, `seekable`, `played`, `naturalHeight`, the dimension bindings, `outerWidth`, `outerHeight` and `devicePixelRatio`; it fails for `duration`, `seeking`, `ended`, `videoWidth`, `videoHeight`, `activeElement`, `naturalWidth` and `readyState` (above), and is checked only against assumed hosts for `innerWidth`, `innerHeight`, `online`, `fullscreenElement`, `pointerLockElement` and `visibilityState`. `naturalHeight` has the same event table as `naturalWidth`, but no theorem is stated for it.
- `nested_eq_dispatch` assumes no capture listeners, at most one event attribute per element for the type, no `disabled` element and no native or managed listeners on the elements; the managed listeners of special elements of inner applications are not on the path.
- `imm_stop_prefix` assumes that no handler throws or that no node has a bubble-phase managed listener of the type.
- Spreading props onto an element ([[ref:event.component.forward]]) is not modelled: the core language has no spread attributes on regular elements.

## Every binding on the machine, the whole log of a dispatch, forwarded events {#sec-annex-d-render-rows-1112-all}

The files `SvelteRender/Rows1112AllBind.lean`, `SvelteRender/Rows1112AllLog.lean` and `SvelteRender/Rows1112AllForward.lean` close gaps of rows 11 and 12 that [[ref:sec-annex-d-render-rows-1112-not-proved]] lists for the two-way bindings not on the machine, the log of a dispatch on paths with capture listeners, native and managed listeners and `disabled` elements, `stopImmediatePropagation()` and the forwarding of events by spread props. [[ref:sec-annex-d-render-rows-1112-all-not-proved]] lists what stays open. `SvelteRender/AxiomsRows1112All.lean` lists every theorem of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]); all depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Every two-way binding as steps of the machine {#sec-annex-d-render-rows-1112-all-bind}

`SvelteRender/Rows1112AllBind.lean` instantiates the composed system of [[ref:sec-annex-d-render-rows-1112-bind]] (`BStep`, `BReach`, the program's assignments, the user's and the host's changes with their events, flushes and `MOp`) with the binding effect of each two-way binding that was not on the machine. `plainMB` is a binding without a deferred focus and without Resync (`rs_nil`: no Resync is pending in any reachable state), so `plain_shows_after_flush` needs no hypothesis on Resync. Each theorem below holds in every state `s` reached by the composed system, after any completed flush of `s` with no event queued in which the binding effect is live, not inert, not dropped and did not throw.

- `group_shows_after_flush` ([[ref:bind.group.checkbox]], [[ref:bind.runtime.update]]): the checked properties of the members of a checkbox group are, in order, whether the bound value includes each group value. The group's members are one element cell holding the list of their checked properties; the user's change assigns an Array of the group values of the checked members in member order (step 3 of [[ref:sec-bindgroup]]; [[ref:bind.group.order]] for a static order of the members). The law of its listener (`groupMB_laws`) is proved from `group_roundtrip`: with pairwise distinct group values, the Array of the values of the checked members includes the value of a member exactly when the member is checked.
- `radio_shows_after_flush` ([[ref:bind.group.radio]]): the checked member is the last member whose group value is the same as the bound value, none when there is none (`lastT`, `radioRun`: setting `checked` of a radio button unchecks the others of its group, so the last one set wins). `radio_unique`: at most one member is checked.
- `select_shows_after_flush` ([[ref:bind.select.single]], [[ref:bind.select.no-match]], [[ref:bind.select.change-event]]): the selected option of a single `select` is the first option whose value is the same as the bound value, none when there is none (`firstSame`).
- `multi_shows_after_flush` ([[ref:bind.select.multiple]]): when the bound value is an Array, the selection is, for each option, whether the Array includes its value. `multi_keeps_invalid` ([[ref:bind.select.multiple-nullish]], [[ref:bind.select.multiple-invalid]]): in every reachable state with a nullish or non-Array bound value, the binding effect writes nothing.
- `content_shows_after_flush` ([[ref:bind.content.set]], [[ref:bind.content.input-event]]): the text of a content binding converted back to the bound type is strictly equal to the bound value, or the bound value is nullish, or the text is the sanitized String of the bound value.
- `files_shows_after_flush` ([[ref:bind.files]]): when the bound value is a FileList, the `files` property is that FileList.
- `muted_shows_after_flush`, `paused_shows_after_flush` ([[ref:bind.media.muted]], [[ref:bind.media.paused]]): the property is ToBoolean of the bound value. `currentTime_shows_after_flush` ([[ref:bind.media.current-time]]): ToNumber of the bound value is NaN or equal to the property.
- The setup of a binding that assigns the bound state before its binding effect first runs is `setupVals`, with the reachable states `SReach`; `sreach_breach` shows that every such state is a state of `BReach`, so the theorems above hold with the setup. `select_setup_selected` and `select_setup_none` ([[ref:bind.select.initial-undefined]]): with an `undefined` bound value, the setup assigns the option value of the selected option, if any, and the first run of the binding effect writes nothing, so the selection is left as it is. `multi_setup_keeps` ([[ref:bind.select.multiple-initial-undefined]]): the setup assigns an Array of the option values of the selected options when one is selected and nothing otherwise, and the first run of the binding effect writes nothing. `media_setup_keeps` ([[ref:bind.media.muted]], [[ref:bind.media.paused]]): with a nullish bound value, the setup assigns the property, and the first run of the binding effect writes nothing (`play()` and `pause()` are not called).
- The laws of each instance (`groupMB_laws`, `radioMB_laws`, `selectMB_laws`, `multiMB_laws`, `contentMB_laws`, `filesMB_laws`) are proved from the laws of the value oracle (`BLaws`) and the hypotheses `StrictIncludes` (strictly equal values have the same `includes`: two strictly equal objects are one object), `DistinctZ` and `Distinct` (the group or option values are pairwise distinct, and none is the same as `null`), `SameStrict` (the comparison of option values agrees with strict equality except for `+0` and `-0`), `SameEquiv` and `FLStrict`; these are hypotheses on the oracle, not axioms.
- The hypotheses can be met together. `plainCells_wf`, `all_wf` and `media_wf` show that `MB.WF`, `Acyclic`, `Std` and `eff < nEff` are met by a graph with the binding effect of each binding of this file. `wO_laws`, `wGv_distinct` and `witness_heq` give an oracle (`wO`, on the values `WV`) that meets every hypothesis on the oracle of this file together with `heq` (the [[Equals]] of the bound state is strict equality) on that graph; `group_multi_nonvacuous` states all the hypotheses of `group_shows_after_flush` and `multi_shows_after_flush` other than the reachable state and the completed flush on one instance.

### The whole log of a dispatch {#sec-annex-d-render-rows-1112-all-log}

`SvelteRender/Rows1112AllLog.lean` defines `rlog`, the calls that the requirements of chapter 12 call for, from the requirements and not from the steps of [[ref:sec-dispatchdelegated]]: the capture-phase listeners of the nodes from the outermost inwards ([[ref:event.delegate.capture-first]]), then, node by node from the target outwards, each node's bubble-phase listeners in the order they were added, where a native listener is its own call ([[ref:event.delegate.after-native]], [[ref:event.delegate.same-node]]), and the first of a bubble-phase managed listener or the delegation root of an application to run on a node is preceded by the delegated handlers, not on a `disabled` element, of the nodes whose nearest such node it is (`rdAt`, from `bnd`; [[ref:event.delegate.path-order]], [[ref:event.delegate.managed-boundary]], [[ref:event.delegate.root-listener-order]], [[ref:event.delegate.disabled]], [[ref:event.delegate.nested-roots]], [[ref:event.delegate.outside-root]], [[ref:event.special.after-delegated]]). `rdAt` makes no exception for a global boundary. The calls of the algorithm (`dAt`, from `walkedBy`, which has the exception of step 7.b) are used only in the proofs. The path is any path of the DOM model of [[ref:sec-annex-d-render-bindings-events-ext]]: any number of applications, capture and bubble listeners, native, managed and root listeners, `disabled` elements, global nodes.

- `full_log_skip`: on every path, when no handler stops propagation, the calls of the DOM dispatch with DispatchDelegated (`domDispatch`) are `rlog` without the delegated calls that step 7.b leaves out (`skipped`: the handler of a node whose boundary is the global document or the global object, after an inner boundary handled the event).
- `full_log_nostop`: on every path on which step 7.b leaves out no delegated handler (`NoGlobalSkip`; `noGlobalSkipB` decides it on a path), when no handler stops propagation, the calls are exactly `rlog`.
- `full_log` ([[ref:event.delegate.stop]], [[ref:event.delegate.stop-managed]], [[ref:event.delegate.native-stop]]): on such a path, either the calls are `rlog` and no call stops, or there is a first call `c` that stops: the calls up to `c` are those of `rlog`, and every call after it is made by a listener of the node of `c` in the phase of `c` (`at_`). When that listener is a managed listener running DispatchDelegated, these calls can be delegated handlers of nodes below that node.
- `full_log_imm` ([[ref:event.delegate.stop]]): the same for the extended dispatch with `stopImmediatePropagation()`, which makes no call after `c` when `c` stopped immediate propagation; like `imm_stop_prefix`, it assumes that no handler throws or that no node has a bubble-phase managed listener of the type.
- `stopped_entry_one`: once a handler stopped propagation, one entry of DispatchDelegated makes at most one more call.
- `native_stop_example`: a native listener that stops propagation, added on a node before a managed listener, makes the managed listener run after only the first delegated handler below it: the DOM dispatch calls `[3, 1, 4]` where `rlog` calls `[3, 1, 2, 4]` ([[ref:sec-annex-d-render-rows-1112-all-not-proved]]).
- `global_skip_example`: an element with a delegated handler that is outside the root of its application (moved to `document.body`) and is the mount target of an inner application: the DOM dispatch calls `[1]`, `rlog` calls `[1, 2]`, the call of `2` is the one that `skipped` leaves out (so the path does not satisfy `NoGlobalSkip`), and without the inner application the dispatch calls `[1, 2]`.

### Forwarded events {#sec-annex-d-render-rows-1112-all-forward}

`SvelteRender/Rows1112AllForward.lean` puts events on the model of ApplySpreadAttributes ([[ref:sec-applyspreadattributes]], [[ref:sec-annex-d-render-unify]]): `handlerOf s k` is the handler of the last event operation for the key `k` in the trace of the element.

- `spread_handler_reach` ([[ref:event.spread.handler]], [[ref:event.spread.update]], [[ref:event.spread.precedence]]): after any sequence of spread objects applied to an element, for an event key `k` (`EvKey`: `on`-prefixed and not `class`, `style`, `value`, `type` or `$$`-prefixed), the handler is the value of `k` in the last object (or undefined when it has none), and no attribute `k` is set; it assumes that no other key normalizes to `k`.
- `forward_handler` ([[ref:event.component.forward]], [[ref:props.rest.contents]]): a component that spreads its rest props between attributes `before` and `after` onto an element forwards the parent's prop `k` with a function `f` as the handler of the element, when it does not declare `k` and `after` has no `k`.
- `spreadNode` puts the element on the dispatch model of [[ref:sec-annex-d-render-bindings-events-ext]]: the calls of [[ref:sec-applyspreadeventhandler]] recorded in the trace (`hrun`, steps 2 to 7) give its delegated handler ([[ref:sec-setdelegatedhandler]]) for a delegated type without `capture`, or its managed listener ([[ref:sec-addmanagedlistener]]) otherwise, which calls the current value of the key.
- `spread_dispatch` ([[ref:event.spread.handler]], [[ref:event.spread.delegated]], [[ref:event.spread.update]]): for a bubbling event of the type of the key on that element, without `stopPropagation()`, every call on the element other than a native listener's is of the current value of the key, which is not nullish (a previous value is no longer called, and none is called while the key is nullish or absent); the current value, when it is not nullish, is called, by the delegation of the boundary that reaches the element or by the managed listener. `log_src`: every call of the dispatch has its handler on its node.
- `forward_called` ([[ref:event.component.forward]]): `forward_handler` and `spread_dispatch` together: the forwarded `f` is called, and it is the only handler of its type called on the element apart from native listeners.

### Generated tests {#sec-annex-d-render-rows-1112-all-tests}

`tools/gen-lean-render-rows-11-12-tests.js` writes `tests/suite/90-formal-render-rows-11-12`:

- `log-NNN`: event attributes of both phases, native and managed listeners of both phases added by attachments, possibly a `disabled` ancestor with a delegated handler, listeners on the mount target, special elements, `stopPropagation()` and `stopImmediatePropagation()`. The handlers called are computed by `xDispatch` through `lake env lean`; the generator checks `noGlobalSkipB` on the path and the calls against `rlog` as `full_log_imm` states. Each test cites the requirements whose situation it contains.
- `fwd-NNN`: rest props spread between attributes, declared or not, changed by the parent (the conclusions of `forward_handler`, `spread_handler_reach` and `spread_dispatch`).
- `group-NNN`, `radio-NNN`, `select-NNN`, `multi-NNN` and `content-NNN`: assignments and user changes, each followed by a flush: the bound value and the element.
- `select-setup-NNN` and `multi-setup-NNN`: the same after a setup with an `undefined` bound value and options with the `selected` attribute (`select_setup_selected`, `multi_setup_keeps`).

The expected values of the binding families are computed in JavaScript from the conclusions of the theorems; the bound value after a user change is the value that the listener of the model assigns, by its definition. Paths that hit `native_stop_example` or `global_skip_example` and nullish content values are not generated. The tests `multi-setup-NNN` with a selected option fail against the reference implementation, which assigns the value of the first selected option instead of an Array ([[ref:sec-annex-f-select-initial]]).

### Simplifications {#sec-annex-d-render-rows-1112-all-simplifications}

- The members of a binding group are one element cell and their binding effects are one effect, so the order of the assigned Array is the order of the members in the model, which is the document order only while the members are not moved ([[ref:bind.group.order]]). Form reset of a group or a `select` ([[ref:bind.select.form-reset]]) is not modelled.
- The Array that a listener of a group or a `select multiple` creates is modelled by its elements (`BOracle.arr`), not as a new object: an assignment of an Array with the same elements as the bound Array is strictly equal to it in the model and changes nothing, where ECMAScript creates a new object and the binding effect runs again with the same result.
- A `select` with no selected option reads `null` on `change`; the specification reads the first enabled option in some cases. The options of a `select` are fixed: [[ref:bind.select.options-change]] and [[ref:bind.select.default-value]] are not modelled. [[ref:bind.select.focused-deferred]] is not modelled (no focus cell for `select`).
- The setup (`setupVals`) is a change of the initial values of the cells, not a step of the binding effect: the binding effect does not write the bound state on the machine (`MB.WF.noWriteSrc`). `BReach` also contains initial states with an `undefined` bound value and no setup; the theorems hold there too, but those states are not states of the program. `select_setup_none` assumes that no option value is the same as the bound value.
- A content binding with a nullish bound value performs [[Set]] of the property inside the binding effect ([[ref:bind.content.nullish]]); that write is not a step of the machine, so the theorem allows any text in that case.
- `bind:paused` assumes that `play()` succeeds; a rejected promise is a later host step not modelled. The listener of `bind:paused` assigns the property after each `play`, `pause` and `canplay` event, not only when it differs from the last known value. `bind:currentTime` compares the bound value with the property, not with the value that the binding last read or wrote, so `currentTime_shows_after_flush` is a theorem about that simplified binding effect.
- `rlog` is defined over the DOM model of [[ref:sec-annex-d-render-bindings-events-ext]]: listeners are not added or removed during the dispatch, and the path is fixed when the dispatch starts.
- `forward_handler` models the rest props as the props of the parent without the declared names, in order (`restOf`, a filter); the component model of [[ref:sec-annex-d-render-rows-1112]] has no rest props, so this is not stated on it. Getters of props are not modelled. `spreadNode` adds the managed listener after the other listeners of the element, and `spread_dispatch` assumes that the element has no other delegated handler or managed listener of the type and no handler stops propagation.
- `StrictIncludes`, `DistinctZ`, `SameStrict`, `SameEquiv`, `Distinct`, `FLStrict`, `NoThrow`, `NoManagedBubble` and `NoGlobalSkip` are hypotheses, and ECMAScript values, SameValueZero, `includes`, IsArray and ToNumber are oracles.

### Not proved {#sec-annex-d-render-rows-1112-all-not-proved}

- `full_log_imm` keeps the hypothesis of `imm_stop_prefix`: a handler that throws while a managed listener walks the path skips the managed listener's handler (step 1.a of [[ref:sec-addmanagedlistener]] propagates the throw), which [[ref:event.delegate.managed-boundary]] now states.
- On a path that does not satisfy `NoGlobalSkip` (an element outside its mount target that is itself the mount target of an inner application), `full_log_skip` gives the calls, which are not `rlog`. The requirements did not say plainly what `rlog` should be there: [[ref:event.delegate.outside-root]] speaks of events dispatched on the moved element, and [[ref:event.delegate.nested-roots]] of events that cross both delegation roots, while here the outer root is not on the path. `rlog` reads them as covering events dispatched on descendants of the moved element; a NOTE after [[ref:event.delegate.outside-root]] now says that they do not, and that step 7.b of [[ref:sec-dispatchdelegated]] skips those handlers, which is `full_log_skip`.
- On a path with a native listener that stops propagation before a bubble-phase managed listener of its node (`native_stop_example`), the requirement [[ref:event.delegate.managed-boundary]] and the algorithm disagreed, and the reference implementation follows the algorithm; the requirement now states the algorithm's behavior (only the innermost delegated handler runs first), but `rlog` is not changed for it, so `full_log` holds there of the algorithm only, with the call that stops as `c`.
- `render`, `mount` and `update` are still not connected to these binding effects, and `Covers` for the read-only bindings is as in [[ref:sec-annex-d-render-rows-1112-not-proved]].
- With `+0` and `-0` as option or group values, `SameStrict` fails, and the theorems for radio groups and `select` do not apply.
- The hypotheses on the reachable state and the completed flush of the `*_shows_after_flush` theorems are not shown to be met by a run of the machine for these bindings (the hypotheses on the graph and the oracle are, see above).

## Updates on a machine with a dynamic effect tree {#sec-annex-d-render-rows-1016}

The files `SvelteRender/Rows1016Machine.lean`, `SvelteRender/Rows1016Store.lean`, `SvelteRender/Rows1016Sim.lean`, `SvelteRender/Rows1016Main.lean` and `SvelteRender/Rows1016Context.lean` run the updates of the instance tree of [[ref:sec-annex-d-render-components]] on an update machine whose effect tree changes: a write of a source is an operation, the next flush creates the new branches of the block effects that the write marked and destroys the old ones, and the instance scripts of the new branches read their context by walking a store of context records. The update machine is a separate model with the shape of the instance tree (the same templates and events; its instantiation and destruction follow `inst` and `tdE` clause by clause). It is not the D.1 machine of [[ref:sec-annex-d-lean-model]]: it is connected to D.1 only on the mount, its first flush and `unmount`, through the instance tree, and the effect graph of D.1 stays static, so the gap of row 15 that [[ref:sec-annex-d-render-link-not-proved]] lists (updates are not run on the D.1 machine) remains. `SvelteRender/AxiomsRows1016.lean` lists every theorem of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]); all depend only on `propext`, `Classical.choice` and `Quot.sound`. The subcommand `render-update` of `svelte-model` (`SvelteRender/Rows1016Command.lean`, [[ref:sec-annex-d-core-executable]]) runs the machine and the instance tree side by side and refuses an input on which they disagree.

### The machine {#sec-annex-d-render-rows-1016-machine}

- A state (`MS`) has the values of the sources (the keys of the branch slots), the store of context records, the root effect with its children (`MNode`: a user effect, with its status and whether it holds a teardown, or a block effect, with its source, its alternatives, its [[Context]] in the store, whether it is dirty, the key of its branch in [[Branches]], and the effects of that branch), and the log.
- `mountM` ([[ref:sec-mount]] steps 2 and 5, [[ref:sec-instantiatecomponent]], [[ref:sec-createeffect]]): the records of the caller's contexts are created first, each linked by [[Parent]] to the next outer one (`storeOf`); each instance creates a record whose [[Parent]] is the context of its creator, runs its instance script (setContext writes its own record; getContext, hasContext and getAllContexts walk the links, [[ref:sec-getcontextmap]]), then its body; a block effect records its context and creates the branch that its key selects.
- `setM` ([[ref:sec-set]], [[ref:sec-internalset]] step 1, [[ref:sec-markreactions]]): a write of an equal value changes nothing; otherwise the value changes and every block effect of the tree whose source is the written one is marked dirty. Writes run nothing.
- `flushM` ([[ref:sec-traverseeffecttree]], [[ref:sec-isdirty]], [[ref:sec-runeffect]], [[ref:sec-updatebranchslot]], [[ref:sec-destroyeffect]], [[ref:sec-runusereffects]]): the traversal visits the tree in tree order; a dirty block effect whose branch key is the current value keeps its branch and the traversal enters it; otherwise it creates the branch of the current value (instantiating its components, with their scripts' events) and then destroys the old branch (its removal, then the teardowns of its user effects in post-order); a clean block effect is entered. Then the user effects that have not run run in tree order.
- `unmountM` ([[ref:sec-unmount]] step 5): the removal of the root, then DestroyEffect of the tree.
- `MReach`: the states reached from `mountM` by any sequence of writes, flushes and `unmount`.

### Theorems {#sec-annex-d-render-rows-1016-theorems}

Invariants of the reachable states (`MReach`):

- `machine_updates`, `machine_reach`: for every sequence of operations, the machine and the instance tree driven by the same operations (`treeOp`: a write changes the keys, a flush is `step`, `unmount` is `unmount`) have the same keys and the same log, the [[Parent]] links of the store go down, and their effects correspond (`SimS`). This is agreement between two models of the same shape: the dirty statuses with `keeps` against the comparison of the slot keys with the new keys, and the store of records against the list of [[Contexts]] of the ancestors.
- `machine_store` ([[ref:sec-component-context-record]], [[ref:sec-getcontextmap]] step 3.c, [[ref:sec-setcontext]] step 3, [[ref:context.set.no-effect-on-ancestors]]): in every reachable state the [[Parent]] links go to earlier records, the store extends the store of the caller's contexts and the root context of `mount`, and every operation keeps every existing record, [[Parent]] and [[Contexts]], and so the chain of every existing context (`ext_op`): records are only added, by the instances that a flush creates.
- `machine_flushed`: after a flush, the effects of every reachable state are those of a `Reach` state of [[ref:sec-annex-d-render-components]] for the current keys, so the laws of that section hold of the machine after any flush.
- `machine_flush_phases` ([[ref:reactivity.effect.order-update]], [[ref:reactivity.inv.effect-order]]): in every reachable state, the events of a flush are the work of the dirty block effects (the instance scripts of the branches they create, the removals of the old branches and their teardowns), none of which is a callback of a user effect, followed by the callbacks of the user effects, in post-order of their instances.
- `machine_flush_order` ([[ref:component.instance.effects-order]], [[ref:reactivity.effect.order-mount]]): in every reachable state, the callbacks that a flush runs are in post-order of their instances.
- `machine_flush_same` ([[ref:if.update.same-branch]], [[ref:component.dynamic.same]], [[ref:render.callee-change]], [[ref:batch.coalesce]]): after a flush of a reachable state, any writes that leave every source with its value at that flush (for example a write and a write back) are followed by a flush that logs nothing: no branch is created or destroyed and no callback runs, although the block effects are marked.
- `machine_unmount_spec` ([[ref:component.unmount]], [[ref:lifecycle.ondestroy.order]]): in every reachable state after a flush, `unmount` logs the removal of the root and then the teardowns of the instance tree mounted with the current keys, in post-order.
- `machine_flush_render` ([[ref:component.instance.in-place]]): in every reachable state, `render` of the translated template succeeds for the current keys, and the instance of every callback that a flush runs has its marker in that DOM. This composes `Integ.render_marks` (a fresh `render` for the keys) with `Link.flush_paths`: the machine has no DOM, and `render` is connected to it only through the values of the sources.
- `machine_flush_reads` ([[ref:context.get]], [[ref:context.get.nearest]], [[ref:context.get.missing]], [[ref:context.has]], [[ref:context.all]], [[ref:context.set.own-component]], [[ref:context.set.no-effect-on-ancestors]]): in every reachable state, every value that a context function gives in the instance script of an instance that a flush creates is the one that the statement gives at a mount with the current keys (`mount_read`): the root context with the setContext calls of the ancestors and of the earlier statements of its own script applied. This states membership of each read, not the order or the completeness of the reads.

Agreement with D.1 on the mount: `machine_d1_mount` and `machine_d1_unmount` say that the callbacks of the first flush after `mount` are those of the flush of the D.1 machine ([[ref:sec-annex-d-render-link]]) and that the teardowns of `unmount` after it are those of `destroyTop` of D.1. They compose `machine_updates` for the operations `[flush]` and `[flush, unmount]` with `Link.machine_mount` and `Link.machine_unmount`; the D.1 graph is built from the instance tree of the mount, not from the state of the update machine, and no update is connected to D.1.

Lemmas (structural, not invariants of reachable states): `inst_sim` and `trav_sim` (one instantiation and one traversal of the machine log what `inst` and `updL` log, and the store is extended), `nearest_chain` (the walk along [[Parent]] equals `inherit` of the chain of [[Contexts]]), `chain_storeOf` (the caller's records give the caller's chain) and `step_runs` (the callbacks of `step` are those of `flushL` after the update).

### Generated tests {#sec-annex-d-render-rows-1016-tests}

`tools/gen-lean-render-rows-1016-tests.js` writes `tests/suite/90-formal-render-rows-10-14-15-16` (`update-NNN`): trees of components with `{#if}` blocks, dynamic components and render tags, rendered by an `{#if}` block or mounted with `mount`, where each step is one click handler that writes several keys in one batch (a write and a write back, an intermediate value, writes in reverse tree order, a slot and a slot inside its current branch), then `flushSync()`. The expected logs come from the update machine (`render-update`); the expected instances in the document come from `instPaths` for the current keys (the instances of the instance tree, whose markers `render` gives by `Integ.render_marks`), not from the machine. A test cites the requirement of the update of a slot only if the slot's block effect exists at the start of the step and no enclosing slot changes in the same batch (otherwise it cites [[ref:reactivity.effect.destroyed-not-run]]); a same-branch requirement only if the branch is rendered and a write of the batch changed the source; [[ref:context.get.nearest]] only for a getContext of a key that two or more ancestors (or the context above the root) set, not shadowed by an earlier setContext of the reader; and [[ref:context.set.no-effect-on-ancestors]] only for a context read by an instance that is not a descendant of a component that set the key, after that component's script ran, which does not see that value.

### Simplifications {#sec-annex-d-render-rows-1016-simplifications}

- This is a new machine that follows the algorithms of D.1 with the shape of the instance tree; it is connected to the D.1 machine of [[ref:sec-annex-d-lean-model]] only on the mount and on `unmount` (`machine_d1_mount`, `machine_d1_unmount`), through the instance tree. The effect graph of D.1 stays static.
- There are no [[Deps]] or [[Reactions]]: each block effect has the one source that its slot reads (a field of the effect), and MarkReactions marks every block effect of the tree with that source. The recording of the dependency by Get ([[ref:sec-get]]) is not modelled.
- There are no batches, versions or previous values: InternalSet ([[ref:sec-internalset]]) is modelled up to step 1 and the change of the value; steps 2 to 7 (RecordPreviousValue, versions, the batch of the write) are not.
- The traversal enters every kept branch, without ResolveRoots. That this gives the same result as ResolveRoots is argued (only block effects are dirty, and every dirty block effect is reached in tree order), not proved.
- IsDirty is decided by the status alone: block effects depend directly on their source (a dynamic component reads it through a `$derived` in the tests). User effects read no signal ([[ref:lifecycle.onmount.untracked]]), so they run once; `$effect.pre` runs during the initialization and is not kept as a record.
- RunUserEffects is one pass over the tree in tree order after the traversal. In the specification the traversal collects the dirty user effects (step 2.d of [[ref:sec-traverseeffecttree]]) and does not enter a branch created during it (step 2.a), so the user effects of new branches arrive through ScheduleEffect and run in a later pass of the same flush. The model's one pass gives the same order here only because every user effect that has not run is in a new instance or a branch kept since its creation, no user effect re-runs, and effects write nothing; this equivalence is argued, not proved.
- The order of the block effects among themselves (tree order of the traversal) holds by construction of the traversal; it is not stated as a separate theorem. `machine_flush_phases` states only that all block effect work comes before every user effect.
- The machine has no DOM: removals are events with a path, teardowns are not related to `render`, and the instances in the document that the tests check come from `instPaths` for the current keys.
- There are no transitions, so [[Outroing]] is always false and a branch is destroyed at once; effects write nothing, so a flush is one batch and one round.
- The field `key` of a block effect is instrumentation for the proofs (the value of the source at its last run); the behaviour uses only the branch key.

### Not proved {#sec-annex-d-render-rows-1016-not-proved}

- Row 14: the effect tree of every directive on the machine, and `render` using `styleDecls` for the `style` attribute, are not done.
- Row 16: `svelte:boundary` in `render` and `svelte:options` at run time are not done. The hoisting of the head by the lowering is proved in [[ref:sec-annex-d-render-rows-1016-head]].
- Row 10: the items of row 10 are not done.
- The update machine is a separate model, not an extension of D.1. That the operations of D.1 other than SuspendOwnedEffects, ResumeOwnedEffects and CreateEffect keep `Settled` on `graphOf` (whose effects read no signal), that every effect that has run holds its teardown when user effects read signals, and that the destructions of every update are runs of DestroyEffect on D.1, are proved in [[ref:sec-annex-d-render-rows-1016-quiet]] and [[ref:sec-annex-d-render-rows-1016-deps]]. The creation of branches is not run on D.1.
- Props, deriveds and effects that read signals are not on the update machine.

## Quiet states of D.1, the destructions of updates on D.1, and the hoisting of `svelte:head` in the lowering {#sec-annex-d-render-rows-1016-quiet}

The files `SvelteRender/Rows1016Quiet.lean`, `SvelteRender/Rows1016Deps.lean`, `SvelteRender/Rows1016Step.lean`, `SvelteRender/Rows1016Head.lean` and `SvelteRender/Rows1016HeadAll.lean` narrow three of the gaps that [[ref:sec-annex-d-render-rows-1016-not-proved]] and [[ref:sec-annex-d-render-link-not-proved]] list for rows 15 and 16. On the graph `graphOf` of [[ref:sec-annex-d-render-link]], whose effects read no signal, the operations of the D.1 machine other than DestroyEffect keep the instance tree settled. On a graph whose user effects read signals, every effect that has run holds the teardown of its last run in every state reached from the initial state. The destructions of every update are runs of DestroyEffect on the D.1 machine. The hoisting of `svelte:head` is a theorem about the lowering of the subcommand `render`, with every `svelte:head` element accounted for. `SvelteRender/AxiomsRows1016W.lean` lists all 90 theorems of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]). They depend only on `propext`, `Classical.choice` and `Quot.sound`, and some depend on none of them.

### Quiet states {#sec-annex-d-render-rows-1016-quiet-states}

All the results of this subsection are on `graphOf`, whose effect functions read no signal. That is an assumption of the encoding of [[ref:sec-annex-d-render-link]], not a requirement. It holds for `onMount` ([[ref:lifecycle.onmount.untracked]]) but not for an `$effect` that reads state, which Set makes run again. On `graphOf`, Set, Get and a flush cannot touch the effects of the tree, so the cases Set, Get and flush below follow from the encoding. [[ref:sec-annex-d-render-rows-1016-deps]] drops the assumption.

- `Quiet effs st`: `st` is reachable on the D.1 graph of the instance tree (`graphOf (rows effs)`), the instance tree is `Settled` in it ([[ref:sec-annex-d-render-link]]), there is no exception and no flush in progress, nothing is scheduled, no effect has [[Deps]], and every effect of the tree that exists is clean.
- `QOp`: the operations of D.1 that apply to the effects of an instance tree from outside a flush: Set ([[ref:sec-set]], [[ref:sec-internalset]], [[ref:sec-markreactions]]), Get outside any reaction ([[ref:sec-get]]), a flush with any round limit ([[ref:sec-flush]]), DestroyEffect of the root, of an effect or of a branch effect of the tree ([[ref:sec-destroyeffect]], `unmount`, step 4 of [[ref:sec-updatebranchslot]]), PauseEffect (steps 1 and 2 of [[ref:sec-pauseeffect]]) and ResumeEffect ([[ref:sec-resumeeffect]]). From a quiet state every flush completes at once (`quiet_flush`), so the outcomes `effect_update_depth_exceeded` and an unhandled exception do not occur here.
- `quiet_mount`: the state after `mount` and its first flush is quiet.
- `quiet_op`, `quiet_ops`: every operation keeps `Quiet`. The operations other than DestroyEffect keep [[Destroyed]], [[Teardown]] and the event log. For any sequence, the teardowns that run, followed by those still to run, are a permutation of those that were to run.
- `machine_ops_settled`: after `mount`, its first flush and any sequence of operations, the state is reachable, `Settled` and quiet. So `destroyD`, `machine_destroy` and `machine_destroys` ([[ref:sec-annex-d-render-link]]), whose hypothesis is `Settled`, hold after any such sequence.
- `machine_ops_silent` ([[ref:sec-markreactions]]): in a quiet state, Set, Get, a flush, PauseEffect and ResumeEffect record no event. This is a consequence of the encoding: no effect of `graphOf` depends on a signal.
- `machine_ops_lifetime` ([[ref:lifecycle.ondestroy]], [[ref:lifecycle.onmount.cleanup]], [[ref:reactivity.inv.teardown-once]]): after `mount` and `flushSync()`, any sequence of these operations followed by `unmount` leaves a reachable state in which no effect of the tree exists. The teardowns that run are a permutation of the teardowns of the instance tree, so each runs exactly once. This extends `machine_lifetime`, which allowed DestroyEffect only.
- `suspend_unsettles` ([[ref:sec-suspendownedeffects]] step 1): suspending a user effect of a mounted tree that holds a teardown calls that teardown once (the event `suspend`, step 1.b) and leaves the effect existing. Step 1.d gives it a teardown that does nothing, which D.1 represents by null, so `Settled`, which compares [[Teardown]] with the teardown of the row, fails. This is an artefact of that encoding, not a second call of the teardown. `QOp` has no suspension because SuspendOwnedEffects applies only to effects owned by a derived, and the effects of an instance tree are not. ResumeOwnedEffects applies only to suspended effects. CreateEffect of a top-level effect applies to the root effect only after `unmount`, and is a new mount.

### User effects that read signals {#sec-annex-d-render-rows-1016-deps}

- `RanTd g st`: every effect that exists and has completed a run ([[HasRun]]) holds the teardown that its run returned (step 8 of [[ref:sec-runeffect]]).
- `Hyp g`: no effect function of the graph throws, and the teardown that a run returns does not depend on what the run read.
- `dops_ranTd` ([[ref:sec-runeffect]], [[ref:sec-createeffect]], [[ref:sec-flush]], [[ref:sec-set]], [[ref:sec-destroyeffect]], [[ref:sec-pauseeffect]], [[ref:sec-resumeeffect]], [[ref:sec-resumeownedeffects]], [[ref:reactivity.inv.teardown-once]], [[ref:reactivity.effect.teardown-before-rerun]]): on every graph of D.1 with `Hyp`, every state reached from the initial state by any sequence of the operations of D.1 other than SuspendOwnedEffects is reachable, satisfies `RanTd`, and has no exception propagating. The operations are Set, Get, flushes with any round limit and any outcome, DestroyEffect and CreateEffect of a top-level effect, PauseEffect, ResumeEffect and ResumeOwnedEffects. The sequence includes the flush of a mount and the flushes that run effects again after Set. RunEffect calls the old teardown (step 4) and stores the new one (step 8.c) within one operation.
- `ranTd_flush_not_error` ([[ref:reactivity.error.effect-no-boundary]]): from such a state, a flush with any round limit completes or reaches the limit (`effect_update_depth_exceeded`), and never ends with an unhandled exception.
- `graphOfD rs rd`: the graph of the rows of an instance tree in which user effect `j` reads the sources `rd j` (an `$effect` that reads state, [[ref:sec-createusereffect]]) and the other effects read nothing, with the kinds, parents and teardowns of `graphOf`.
- `tree_ranTd`: on `graphOfD (rows effs) rd`, for every `rd`, in every state of `dops_ranTd`, every effect of the tree that exists and has run holds the teardown of its row (`Settled` restricted to the effects that have run), and no flush ends with an unhandled exception.
- Evaluated examples (`#guard`, not theorems): with a root effect and one user effect that reads source 0, Set followed by a flush gives the events `teardown 1 false, run 1 true`; a flush with round limit 0 runs nothing; `unmount` then calls the teardown once.

### The destructions of updates on D.1 {#sec-annex-d-render-rows-1016-step}

- `swL σ' 1 es`: the branch effects of the slots whose branches an update to the keys `σ'` switches, with their positions in the D.1 graph, in tree order. A slot that keeps its branch is entered. A slot that switches gives its branch, and its descendants are not visited.
- `step_td`: the teardowns that `Comp.step σ' es` logs are the teardowns of those branches, in that order (`tdL`).
- `machine_step_teardowns` ([[ref:sec-flush]], [[ref:sec-traverseeffecttree]], step 4 of [[ref:sec-updatebranchslot]], [[ref:sec-destroyeffect]], [[ref:sec-destroyeffectchildren]], [[ref:if.update.switch]], [[ref:component.dynamic.switch]], [[ref:render.callee-change]], [[ref:lifecycle.ondestroy.order]], [[ref:reactivity.inv.teardown-once]]): take any state of a run of the instance tree (`Reach`) with the keys `σ`, and any update to `σ'`. The teardowns that the update runs are exactly, in the same order, the teardowns that the D.1 machine runs when it applies DestroyEffect to the branch effects of `swL σ' 1`, one after the other, starting from the state after the first flush of a mount with the keys `σ`. The machine is quiet afterwards, so the theorems above apply from there.
- `machine_flush_teardowns_d1`: the same for every flush of every reachable state of the update machine of [[ref:sec-annex-d-render-rows-1016]]. The theorem exposes the instance tree `es` that the state simulates: the events of the flush are those of `Comp.step` of `es` with the current keys. Either `es` is still the tree of `mount` (no user effect has run, so the flush runs no teardown), or `es` is reachable with the keys `σ` of its last flush (`Reach σ es`), and then the teardowns of the flush are those of the D.1 run above with these keys `σ`.

### The hoisting of `svelte:head` in the lowering {#sec-annex-d-render-rows-1016-head}

- `lowerFragU_split` ([[ref:sec-instantiatefragment]], [[ref:sec-cleanfragmentnodes]]): the lowering of a fragment that the subcommand `render` uses (`lowerFragU`, [[ref:sec-annex-d-render-unify]]) is its declarations (`lowerDeclsU_decl`: const tags and snippet blocks only), then the pseudo-elements of its special elements in source order (`lowerSpecialsU_special`), then the lowering of the nodes that CleanFragmentNodes keeps (`cleanN`). This is the definition of `lowerFragU`, unfolded, so the order of the head content below holds by construction of the lowering.
- `cleanN_no_head`, `cleanN_keeps_comp` (step 1 of [[ref:sec-cleanfragmentnodes]]): CleanFragmentNodes keeps no `svelte:head` element, and it keeps every component element of the fragment.
- `render_lowered_hoist` ([[ref:svelte-head.hoisted]], [[ref:svelte-head.client.insert]]): this holds for every fragment that `lowerFragU` accepts and every evaluation in which `render` of the lowered fragment succeeds. The DOM is the DOM of the special pseudo-elements, which are not in place (`stripL` is empty), followed by the DOM of the kept nodes. So the head content of the DOM (`headL`) is what the pseudo-elements render first, then the head content of the nodes in place, including every component of the fragment, wherever the `svelte:head` element is in the source.
- `lowerSpecialsU_heads` ([[ref:sec-svelte-head]], [[ref:sec-cleanfragmentnodes]] step 1): the `svelte:head` pseudo-elements that the lowering produces correspond one to one, in source order, to the `svelte:head` elements of the fragment (`headEls`). Each is the lowering of the children of its element, with the `title` elements after the other content (`HeadLow`). The other special pseudo-elements have no content.
- `render_lowered_heads` ([[ref:svelte-head.hoisted]], [[ref:svelte-head.client.insert]]): the head content of the DOM is, for each `svelte:head` element of the fragment in source order, the DOM of the lowering of its children with the head content nested in it, followed by the head content of the nodes in place. No `svelte:head` element is dropped or duplicated. Before this, the hoisting was an input of the hand translation `compBody` of `render_head`.

### Generated tests {#sec-annex-d-render-rows-1016-quiet-tests}

`tools/gen-lean-render-rows-1016w-tests.js` writes `tests/suite/90-formal-render-rows-1016w` (5 tests). These tests belong to row 14. They check `styleDecls` of [[ref:sec-annex-d-render-integration-style]], not the theorems of this section, which have no generated tests. Each test is an element with a `style` attribute and `style:` directives, and the same attribute without directives as a control. The declarations of the attribute have the comment delimiters `/*` and `*/` inside strings or url tokens, or a real comment that contains a quote. The expected declarations come from `styleDecls` with `CssTok.tok` through `svelte-model render-integration`. The declaration block (an important declaration wins, otherwise the last one) and the trimming of values are computed by the generator in JavaScript, not in Lean. The test serializes each expected value with the CSS object model of the document (`setProperty`), so that the quotes of a string are those of the serializer. The tests run in the modes `client`, `server` (the server HTML is parsed into a `div`) and `hydrate`, in jsdom, not in a browser. Against svelte 5.59.2, the 5 controls pass in every mode, and 4 of the 5 tests fail on the element with directives in all three modes; they are expected failures of [[ref:sec-annex-f-style-comment]]. The test whose comment is a real comment passes.

### Simplifications {#sec-annex-d-render-rows-1016-quiet-simplifications}

- `Quiet`, `machine_ops_settled`, `machine_ops_silent` and `machine_ops_lifetime` are on `graphOf`, whose effects read no signal. With signals (`graphOfD`), only `RanTd` is proved.
- `graphOfD`: a user effect reads a fixed list of sources, in order, and does not write, throw or read deriveds. Its teardown does not depend on what it read, and does nothing. Block, branch and root effects read nothing, so Set never makes a block effect switch its branch on D.1. That switching is the update machine of [[ref:sec-annex-d-render-rows-1016]].
- PauseEffect is steps 1 and 2 of [[ref:sec-pauseeffect]]. Step 3 is a separate DestroyEffect, and transitions are not modelled. ResumeEffect does not restart intros (step 2.c of [[ref:sec-resumeeffect]]). On `graphOf`, step 2.b schedules nothing, since every effect is clean.
- The D.1 graph stays static. `machine_step_teardowns` runs the destructions of an update on D.1 from the state after the first flush of a mount with the old keys, not from a state that D.1 reached by earlier updates. Such a state does not exist on D.1, because D.1 cannot create a branch. Step 4 of [[ref:sec-updatebranchslot]] is DestroyEffect of the old branch at once: without transitions, PauseEffect and [[Outroing]] do nothing observable, as in `Comp.step`.
- `QOp` and `DOp` leave out SuspendOwnedEffects; `QOp` also leaves out ResumeOwnedEffects and CreateEffect of a top-level effect, for the reasons that `suspend_unsettles` and the text above give.
- `render_lowered_hoist` and `render_lowered_heads` are about one fragment. They do not restate `render_head` for whole component trees through `lowerFragU`.

### Not proved {#sec-annex-d-render-rows-1016-quiet-not-proved}

- With user effects that read signals, the lifetime of the instance tree (`destroyD`, `machine_destroys`, each teardown exactly once with `unmount` at the end, as a permutation of `tdL`) is not proved: `RanTd` covers only the effects that have run, and `Settled` after the first flush of `graphOfD` is not proved. That Set makes exactly the effects that read the source run again is shown only by the evaluated examples.
- The creation of branches by an update is still not an operation of D.1. The callbacks of an update are compared with a separate mount of the new keys (`step_runs_machine`).
- `render` still splits the `style` attribute at every `;`. `Agrees` cannot be discharged in Lean without lemmas about `String.splitOn`, so `render` does not use `styleDecls`, and the generated tests use `styleDecls` directly. The instance `CssTok.tok` of the CSS tokenizer oracle has no escapes, so it mis-tokenizes an escaped identifier and `styleDecls` drops the whole declaration: for `col\6f r: red !important; height: 1px` it gives only `height`, with or without directives, while the CSS tokenizer gives the property `color`. A generated test with an escaped property name would encode a wrong expectation for the control too, so there is none.
- The order of the `svelte:head` content of several components ([[ref:svelte-head.client.order]]) is not proved through `lowerFragU`.
- The effect tree of every directive on D.1, `svelte:boundary` in `render` (its functions remain the small model of [[ref:sec-annex-d-render-components]]), `svelte:options` at run time, the items of row 10, and context functions in deriveds, after `await` and in nested instances are not done.

## Liveness under frame sequences and the timing of runs on the units machine {#sec-annex-d-render-rows-091321}

`SvelteRender/Rows091321Frame.lean`, `SvelteRender/Rows091321Live.lean`, `SvelteRender/Rows091321Timing.lean` and `SvelteRender/Rows091321TimingReach.lean` extend [[ref:sec-annex-d-render-motion-live]] on the machine of removable units of [[ref:sec-annex-d-render-motion-units]] (`#if`, `#key`, `#each` and `svelte:element` units, updated by `updL` in a flush). `SvelteRender/Rows091321Command.lean` is the executable. The axiom audit is `SvelteRender/AxiomsRows091321.lean`.

### Animation frames at their clock time {#sec-annex-d-render-rows-091321-frame}

`frame` of the units machine processes a due run with the clock set to its due time, so a delayed StartRun and a FinishRun happen at the time at which the delay or the animation ends. In the reference implementation they happen when the `finish` event of the animation is dispatched, which is in the animation frame that follows that time ([[ref:sec-startrun]] steps 7 to 10, [[ref:sec-finishrun]]). Chapter 13 did not say when they happen relative to animation frames, nor in which order the runs that end in one frame are processed; it now does ([[ref:sec-runtransition]], after the algorithm): at the time of the first frame at or after the due time, in order of due time. `frameF C S T` follows that:

- `settleF` processes every run due at or before `T`, earliest first (`nextDue`), with the clock at `T`: a run whose delay has ended starts at `T` and reads the progress of its counterpart at `T` ([[ref:sec-runtransition]] step 6.a.iii, [[ref:sec-startrun]] steps 3 to 8); a run whose animation has ended finishes ([[ref:sec-finishrun]]); the units that become finished are destroyed (`sweep`, [[ref:sec-outros]]).
- `tickRuns` then gives `tick` the progress at `T` of every run that plays, is not aborted and started at or before `T`, including a run that this frame started ([[ref:sec-startrun]] step 9, [[ref:transition.run.tick]], [[ref:transition.run.easing]]).

`FReach C S`: the states reached by `mount`, flushes, the resolution of `later` content and `frameF` at any time. `AllI` collects the invariants of [[ref:sec-annex-d-render-motion-int]], [[ref:sec-annex-d-render-motion-live]] and `LInv`, and `freach_all : FReach C S → AllI C S`.

- `frameF_starts_all`: a frame at or after the end of every delay leaves no run that is not aborted waiting.
- `frameF_finishes_all`: from a state in which no run waits, a frame at or after the end of every animation finishes or aborts every run.
- `freach_live` ([[ref:transition.outro.wait]], [[ref:sec-pausetransitions]], [[ref:sec-outros]], [[ref:transition.outro.each-group]]): two late enough frames finish every run. One frame does not suffice: a run that it starts plays from the time of that frame.

```lean
theorem freach_live {C : UCtx F} {S : UState F} (h : FReach C S) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      Settled (frameF C (frameF C S T1) T2) ∧ (∀ q, pendb (frameF C (frameF C S T1) T2) q = false) ∧
      (∀ blk ∈ blocksL (frameF C (frameF C S T1) T2).tree, ∀ u ∈ blk, u.st = .on)
```

### Liveness under any sequence of frames {#sec-annex-d-render-rows-091321-live}

`frames C S Ts k` is the state after `k` frames `frameF` at the times `Ts 0`, ..., `Ts (k-1)`. `Passes Ts` says that the frame times exceed every bound infinitely often; `Settled S` that every run has finished or been aborted ([[ref:sec-finishrun]], [[ref:sec-abortrun]]).

- `frames_settle`: for frame times that pass every bound, after finitely many frames every run is finished or aborted, and it stays so (`Settled.evo`: the runs only evolve, `REvo`).
- `settled_done` and `alli_settled_done` ([[ref:sec-pausetransitions]], [[ref:sec-outros]], [[ref:transition.outro.each-group]]): on a reachable state whose runs are all finished or aborted, no removal is pending and no unit of any block is being removed.
- `reach_live_frames`, `reach_live_fixed` ([[ref:transition.outro.wait]]): from every `FReach` state, frame times that pass every bound, and in particular frames every `δ > 0` milliseconds (`fixedTimes`, with an Archimedean `F`), reach a state from which on every run is finished or aborted, no removal is pending and no unit is being removed.

```lean
theorem reach_live_fixed {S : UState F} (h : FReach C S) (δ : F) (hδ : 0 < δ)
    (harch : ∀ x : F, ∃ n : Nat, x ≤ Motion.natF n) :
    ∃ K, ∀ k, K ≤ k →
      Settled (frames C S (fixedTimes S.now δ) k) ∧
      (∀ q, pendb (frames C S (fixedTimes S.now δ) k) q = false) ∧
      (∀ blk ∈ blocksL (frames C S (fixedTimes S.now δ) k).tree, ∀ u ∈ blk, u.st = .on)
```

### The timing invariant {#sec-annex-d-render-rows-091321-timing}

`MReach C S`: the states reached by `mount`, flushes, the resolution of `later` content and frames `frameF` at times at or after the clock of the state (`requestAnimationFrame` times do not decrease, [[ref:transition.run.tick]]); `MReach.freach` maps it to `FReach`. `CfgOK C`: delays and durations are not negative. `TIL C S lo` holds of every run of the state, with a lower bound `lo ≤ S.now` for due times, and `TI C S` is `TIL C S S.now`:

- a run that plays has the timing of StartRun for its configuration and target ([[ref:sec-startrun]] steps 3, 4 and 8: `startTiming`), started at or before the clock; its start point is 1 − target without a counterpart, and otherwise the progress (RunProgress, [[ref:sec-runprogress]]) that its counterpart had at that start time; the counterpart is an earlier run, aborted ([[ref:sec-abortrun]]) and so frozen, and if it played it had started by then ([[ref:sec-transition-reversal]], [[ref:transition.reverse.intro-to-outro]], [[ref:transition.reverse.outro-to-intro]]);
- a run with a counterpart belongs to a manager, and the counterpart is a run of the same manager in the opposite direction ([[ref:sec-transitionin]] step 4, [[ref:sec-transitionout]] step 3); a run of a manager has the element of the manager; the intro and outro runs of a manager are runs of that manager in that direction;
- a run that is not aborted and waits is due at or after `lo` ([[ref:sec-runtransition]] step 6); one that plays ends at or after `lo` ([[ref:sec-startrun]] step 10);
- the runs of the managers are runs of the state.

`mreach_ti : CfgOK C → MReach C S → TI C S`. The proof follows every operation of the machine (`tk_*`): RunTransition with GetConfig (deferred configurations included), TransitionIn, TransitionOut, PauseTransitions and ResumeTransitions of units, ApplyAnimation ([[ref:sec-applyanimation]]), StopTransitions and the teardown in destruction ([[ref:sec-destroyeffect]], [[ref:sec-stoptransitions]]), the sweep ([[ref:sec-outros]]), the failure of a boundary, instantiation ([[ref:sec-instantiatefragment]], [[ref:sec-createtransitionmanager]]), the update of `#if`, `#key`, `svelte:element` and keyed `#each` blocks ([[ref:sec-createifblock]], [[ref:sec-createkeyblock]], [[ref:sec-createsvelteelement]], [[ref:sec-createeachblock]]), the resolution of `later` content ([[ref:transition.intro.async]]) and `frameF`. Only StartRun and FinishRun change a phase, of a run that is not aborted. Inside a frame the clock moves to `T` before the first due run is processed (`TIL.raise`), and the due times keep the lower bound of the clock before the frame (`ti_settleF`); after the frame nothing is due before `T` and `TI` holds again (`ti_frameF`).

### Theorems on reachable states {#sec-annex-d-render-rows-091321-theorems}

`EasOK C`: every easing function maps [0, 1] into [0, 1] ([[ref:transition.run.easing]]).

- `reach_counterpart` ([[ref:sec-transition-reversal]], [[ref:sec-transitionin]] step 4, [[ref:sec-transitionout]] step 3, [[ref:sec-runtransition]] step 3): on every `MReach` state, a run with a counterpart `c` belongs to a manager `m`; `c` is an earlier run of `m` in the opposite direction, and `c`, the run and `m` have the same element.
- `reach_reverse` ([[ref:sec-transition-reversal]], [[ref:transition.reverse.intro-to-outro]], [[ref:transition.reverse.outro-to-intro]], [[ref:sec-startrun]] steps 3 and 4): on every `MReach` state, a run that plays started at or before the clock; without a counterpart its timing is `startTiming` from 1 − target; with a counterpart `c`, `c` is an earlier run of the same manager and element in the opposite direction, aborted, and the run started from the progress `progR w s` of that run at the start time `s` and lasts `duration × |target − progR w s|`.
- `reach_progress` ([[ref:sec-runprogress]], [[ref:transition.run.easing]], [[ref:transition.run.tick]]): with `EasOK`, the progress of every run that plays is in [0, 1] at every time from its start, which includes the value that a frame gives to `tick`. `TI.t1_unit` (the start points are in [0, 1], by induction on the counterpart chain) and `TI.dur_le` (a run lasts at most its configured duration) are the steps.
- `reach_due_ge` ([[ref:sec-runtransition]] step 6, [[ref:sec-startrun]] step 10): no run that is not aborted is due before the clock.
- `reach_live_two` ([[ref:sec-runtransition]] step 6.a.iii, [[ref:sec-startrun]] steps 7, 8 and 10, [[ref:sec-finishrun]], [[ref:sec-pausetransitions]], [[ref:transition.outro.wait]]): with `CfgOK`, `EasOK` and durations bounded by `D`, from every `MReach` state there is a bound `B` (the clock and the latest end of a delay) such that a frame at any `T ≥ B` starts every waiting run at `T`, and a second frame at any `T' ≥ T + D` finishes or aborts every run, and leaves no pending removal and no unit being removed. Unlike `freach_live`, the second bound does not depend on the state after the first frame.

```lean
theorem reach_reverse (hC : CfgOK C) {S : UState F} (h : MReach C S) {r : Nat} {x : URun F} {tm : Timing F}
    (hx : S.runs[r]? = some x) (hp : x.phase = .play tm) :
    tm.start ≤ S.now ∧
    (x.cp = none → tm = startTiming (C.cfg x.cfg) (tgt x) (1 - tgt x) tm.start) ∧
    (∀ c, x.cp = some c → c < r ∧ ∃ w, S.runs[c]? = some w ∧ w.aborted = true ∧
      w.mgr = x.mgr ∧ w.el = x.el ∧ w.intro = !x.intro ∧
      tm = startTiming (C.cfg x.cfg) (tgt x) (progR w tm.start) tm.start ∧
      tm.dur = (C.cfg x.cfg).duration * fabs (tgt x - progR w tm.start))

theorem reach_live_two (hC : CfgOK C) (hE : EasOK C) (D : F) (hD : ∀ i, (C.cfg i).duration ≤ D)
    {S : UState F} (h : MReach C S) :
    ∃ B : F, S.now ≤ B ∧ ∀ T : F, B ≤ T → ∀ T' : F, T + D ≤ T' →
      Settled (frameF C (frameF C S T) T') ∧ (∀ q, pendb (frameF C (frameF C S T) T') q = false) ∧
      (∀ blk ∈ blocksL (frameF C (frameF C S T) T').tree, ∀ u ∈ blk, u.st = .on)
```

### Executable {#sec-annex-d-render-rows-091321-executable}

`svelte-model motion-frames` ([[ref:sec-annex-d-core-executable]]) takes the input of `motion-units` with the steps `{"set": ...}` (a flush), `{"resolve": true}` and `{"frame": T}` (one `frameF` at `T`, which must not be before the clock), and gives the output of `motion-units`. An entry of `runs` also gives the counterpart, the step that requested the run, and the start time, duration and step of its animation.

### Generated tests {#sec-annex-d-render-rows-091321-tests}

`tools/gen-lean-render-rows-091321-tests.js` writes `tests/suite/90-formal-render-rows-091321` with the template and observations of [[ref:sec-annex-d-render-motion-live-tests]] and the model `motion-frames`. Delays are 0, 20, 30 or 50 ms, and easings are `linear`, `cubicOut`, `quadIn`, `cubicInOut` and, in `fixed`, `backOut`.

- `fixed-NNN`: updates of an `#if` with a nested keyed `#each` and of a `#key` block, then one frame every 16 ms (`reach_live_fixed`).
- `two-NNN`: updates with no frame between them, then one frame 1000 ms later that starts a delayed run, and a second frame one maximal duration after it (`reach_live_two`).
- `reverse-NNN`: an `#if` toggled while its transitions wait or run, with a frame every 20 ms and `tick` (`reach_reverse`, `reach_progress`, [[ref:transition.run.tick]], [[ref:transition.run.easing]]).

The generator fails if the model output contradicts the conclusions (an element inert or a unit being removed after the last frame, or a `tick` value outside [0, 1] for an easing of `EasOK`). It leaves out scenarios in which two runs of one element are processed by one frame (the model takes them in order of due time, the harness in order of creation), and scenarios that depend on two differences between the conformance harness and Web Animations: the harness rounds the duration of an animation to an integer, and it runs the `finish` handler of a delay animation before it updates the animations created after it, so the counterpart progress read at that point is that of the previous frame. With both differences removed from a copy of the harness, the scenarios left out for them also pass. All 36 tests pass on the reference implementation.

### Simplifications {#sec-annex-d-render-rows-091321-simplifications}

- The clock of `MReach` does not go back; `FReach` allows any frame time, and the timing theorems do not hold for a frame before the clock.
- Inside a frame, due runs are processed in order of due time, as Web Animations orders finish events by their scheduled time. Runs of one element with the same frame are not tested, because the harness orders them by creation.
- `CfgOK` (no negative delay or duration) is a hypothesis of the timing theorems. `EasOK` excludes easing functions that overshoot (`backOut`, `elasticOut` of [[ref:sec-stdlib-motion]]). It is needed only by `reach_progress` and `reach_live_two`, through the bound on durations; `freach_live` and `reach_live_fixed` hold for any easing. `reach_live_two` also needs a bound on the durations of the configurations of the program.
- `reach_live_fixed` needs an Archimedean field for its frame times; the other theorems are for any ordered field.
- The counterpart is proved to be a run of the same manager and element in the opposite direction, not the latest such run.
- The values given to `tick` are bounded through the runs (`reach_progress` at every time from the start of a run), not through the log of the machine. The tests do not compare `tick` calls at the frame or flush at which a run starts.

### Not proved {#sec-annex-d-render-rows-091321-not-proved}

- No simulation relates the units machine to the `#if` machine of [[ref:sec-annex-d-render-motion]]: its theorems on TransitionsOf, local and global intros and events are not transferred, and the reversal theorems are proved again on the units machine instead.
- The units machine is connected to `render` and `update` in [[ref:sec-annex-d-render-rows-091321-doc]] for templates of `DocT`; `mount` of [[ref:sec-annex-d-render-theorems]] is reached through `update_view` and `mount_view` only.
- `frame` of the units machine, used by `Reach` of [[ref:sec-annex-d-render-motion-int]] and [[ref:sec-annex-d-render-motion-units]], still processes runs at their due time; the theorems of those sections are stated again for `FReach`, whose `frameF` follows the reference implementation, in [[ref:sec-annex-d-render-rows-091321-doc-freach]].
- Events (`introstart`, `outroend` and the others) have no theorem on the units machine.
- Row 21: parameter defaults and SplitCssUnit, the warning of `slide`, the length of `draw`, the configuration objects, the `spring` store and `on` with `capture`, options and its remover are not done.
- Row 9: thenables in the executables, animations apart from the each block, and the syntax error classifier are not done.

## The shown content of the units machine, `render` and `update` {#sec-annex-d-render-rows-091321-doc}

`SvelteRender/Rows091321DocEnv.lean`, `SvelteRender/Rows091321Doc.lean`, `SvelteRender/Rows091321DocRender.lean`, `SvelteRender/Rows091321DocReuse.lean` and `SvelteRender/Rows091321FReach.lean` connect the machine of removable units of [[ref:sec-annex-d-render-motion-units]] with frames at their clock time (`frameF`, [[ref:sec-annex-d-render-rows-091321]]) to `render` and `update` of [[ref:sec-annex-d-render-theorems]]. The axiom audit is `SvelteRender/AxiomsRows091321Doc.lean`; it lists every theorem of these files under `#guard_msgs`, and all depend only on `propext`, `Classical.choice` and `Quot.sound`. `SvelteRender/Rows091321DocCommand.lean` adds the subcommand `motion-frames-ids` of `svelte-model` for the generated tests.

### Values and the failed flag {#sec-annex-d-render-rows-091321-doc-env}

Only a flush writes the values of the variables ([[ref:sec-flush]]): every other operation of the machine (the transition algorithms, instantiation, destruction, UpdateBranchSlot, the update of an each block, the sweep, the due runs, the frames, `later` content) keeps `env` (`*_env`). Destruction, the sweep, the due runs and the frames keep `failed`, which only an error of a transition function sets ([[ref:transition.fn.error]], `*_fl`).

### The shown content {#sec-annex-d-render-rows-091321-doc-shown}

`DocL σ ns is` says that the units of the tree `is` that are not being removed (`onU`) are those that the template `ns` selects for the values `σ`, recursively in their content: one unit with key `[1]` for a truthy `#if` condition and none for a falsy one ([[ref:if.select]], [[ref:if.truthiness]]), one unit with the current key for a `#key` block ([[ref:key.initial]]), one unit with the current tag for a truthy tag of `<svelte:element>` and none for a falsy one, holding one element ([[ref:svelte-element.create]], [[ref:svelte-element.falsy]]), and for a keyed each block one shown item per element of the list with that element as its key ([[ref:each.render]]; `DocL` says nothing about the order of the items or about which DOM nodes they are). `KDL` says that the keys of the units of every block are distinct, also in units being removed ([[ref:sec-updatebranchslot]] step 1, [[ref:sec-createeachblock]] step 3.d.v). Units being removed may be anywhere else.

- `updL_doc` ([[ref:sec-flush]], [[ref:sec-updatebranchslot]], [[ref:sec-createeachblock]], [[ref:sec-createifblock]], [[ref:sec-createkeyblock]], [[ref:sec-createsvelteelement]], [[ref:transition.svelte-element.replace]], [[ref:sec-resumetransitions]]): from content of the shape of the template (`ConfL`) with distinct keys, the update of the blocks of a flush gives content whose shown units are those that `DocL` selects for the values of the state, of the same shape and with distinct keys. It rests on `slotUpd_doc` (UpdateBranchSlot keeps, resumes and updates the unit of the wanted key, pauses the others and creates it when it is missing), `eachUpd_doc` (the shown items are a permutation of the list: kept and resumed items, then new ones) and `dynUpd_doc` (a change of a truthy tag destroys the element and creates the new one).
- `sweepL_doc`, `sweepL_kd`, `good_settle`, `good_settleF`, `good_frameF`, `good_finish` ([[ref:sec-outros]], [[ref:sec-startrun]], [[ref:sec-finishrun]]): destroying finished units, processing due runs and frames keep `DocL` and `KDL`; `resolveL_id`: without `later` content, the resolution of promises leaves the tree.
- `instL_doc` ([[ref:sec-instantiatefragment]]): instantiation gives the selected content.
- `kreach_doc`: on every state of `KReach` (`mount`, flushes, frames `frameF` and `resolve`, where the initial values and every flush give the lists of each blocks no duplicate key, [[ref:each.key.duplicate]]) whose boundary has not failed, `DocL` and `KDL` hold for the current values.
- `doc_proj`, `kreach_proj`: `projL`, the shown content (elements, and the elements of `<svelte:element>` with the tag of their unit, without units being removed, and the items of an each block in list order), is `denL`, the content that the template selects for the values. So the shown content of every reachable state depends only on the current values, not on the history of updates, outros, resumptions and frames. `projL` leaves out the units being removed, which stay in the document ([[ref:transition.outro.wait]]), and puts the items of an each block in list order itself, because the tree of the machine does not keep the order of the DOM nodes; so these theorems prove neither [[ref:each.keyed.order]] nor where the nodes of units being removed are.

### `render` and `update` {#sec-annex-d-render-rows-091321-doc-render}

`trL` translates the template of the machine to the core language: an element to an element without attributes, `#if` to `{#if x}`, `#key` to `{#key x}`, an each block to `{#each x}` without context, index or key (the DOM of `render` does not depend on the key apart from duplicates, which `KReach` excludes) and `<svelte:element>` to `<svelte:element this={x}>`, with `x` the expression `varJs v`; a nested `mount` adds no node. `VarsT` is the oracle hypothesis that the evaluation of `varJs v` agrees with `σ v` for the variables of the blocks of the template only, and for each block only in what its algorithm reads: ToBoolean for an `#if` block ([[ref:if.truthiness]]), the length of the list for an each block ([[ref:sec-eachcollectiontolist]]), ToBoolean and, when truthy, the String `tagOf (σ v)` for a `<svelte:element>` ([[ref:sec-createsvelteelement]]), and only that the evaluation succeeds for a `#key` block. So the JavaScript values may be booleans, arrays, numbers and Strings, as in the generated tests: `varsT_exT` shows it for `true` (`#if`), `0` (`#key`), `[1, 2]` (each) and `"div"` (`<svelte:element>`) under an evaluation `ctxJ` with the ToBoolean of JavaScript and a String only for a String, and shows that the stronger hypothesis `VarsOK` (every variable agrees in ToBoolean, length and String at once) fails for them; `render_exT` is `render_tr` for that example. `varsT_of_ok` and `varsOK_ctx0` show that `VarsOK` implies `VarsT` and can be satisfied.

- `rList_tr`, `render_tr` ([[ref:sec-instantiatefragment]], [[ref:sec-createifblock]], [[ref:sec-createkeyblock]], [[ref:sec-createeachblock]], [[ref:sec-createsvelteelement]], [[ref:sec-createdynamicelement]]): `render` of the translation gives the DOM forest `toTL` of `denL σ`.
- `kreach_render`, `kreach_update`: on every reachable state whose boundary has not failed, `render` of the translation, and the view of every well-formed healthy instance after `update` (by `update_view`), is the DOM forest of the shown content of the tree.

```lean
inductive KReach (C : UCtx F) : UState F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) (hk : KeysND (envVal env0) C.prog) :
      KReach C (mount C env0 intro)
  | flush {S : UState F} (writes : List (Nat × Val)) (h : KReach C S)
      (hk : KeysND (envVal (writes.reverse ++ S.env)) C.prog) : KReach C (flush C S writes)
  | frame {S : UState F} (T : F) (h : KReach C S) : KReach C (frameF C S T)
  | resolve {S : UState F} (h : KReach C S) : KReach C (resolve C S)

theorem kreach_doc (hT : DocT C.prog = true) {S : UState F} (h : KReach C S) :
    S.failed = false → DocL S.var C.prog S.tree ∧ KDL C.prog S.tree

theorem kreach_proj {U : UCtx F} (hT : DocT U.prog = true) {S : UState F} (h : KReach U S) (hf : S.failed = false) :
    projL S.var U.prog S.tree = denL S.var U.prog

theorem kreach_update {U : UCtx F} (hT : DocT U.prog = true) {S : UState F} (h : KReach U S)
    (hf : S.failed = false) (g n : Nat) (p : List Nat) (sc : Scope V) (hv : VarsT varJs tagOf K sc S.var U.prog)
    (is : List (Inst V)) (hw : WFs P (trL nm varJs U.prog) is) (hh : Inst.healthyL is = true) :
    (update P K g (n + 1) p sc (trL nm varJs U.prog) is).map Inst.viewL =
      .ok (toTL nm tagOf (projL S.var U.prog S.tree))
```

### Kept units {#sec-annex-d-render-rows-091321-doc-reuse}

`SvelteRender/Rows091321DocReuse.lean` proves that the update operations of the machine keep a unit that they select again instead of creating it. These are properties of the operations for every state; they are not lifted to the position of a block in the tree of a reachable state.

- `slotUpd_reuse` ([[ref:sec-updatebranchslot]] steps 1, 2 and 4, [[ref:transition.outro.resume]]): when a branch slot has a unit with the selected key, shown or being removed, the units after UpdateBranchSlot include a shown unit with that key whose content is the update of the content of the old unit, not a new instantiation.
- `eachUpd_reuse` ([[ref:sec-createeachblock]] step 3.d.v, [[ref:each.keyed.reuse]], [[ref:transition.outro.each-group-resume]]): after the update of a keyed each block, an item whose key is in the new list is a shown item with the same key; if it was being removed its content is the old content and it has left its outro group, and if it was shown its content is the update of the old content.
- `updL_flat`, `eachUpd_reuse_flat` ([[ref:each.keyed.reuse]]): the update of content made of elements only returns it unchanged, so in an each block of `DocT` a kept or resumed item has exactly its old element instances after the update.

### The invariants of the units machine with frames at their clock time {#sec-annex-d-render-rows-091321-doc-freach}

`SvelteRender/Rows091321FReach.lean` states the theorems of [[ref:sec-annex-d-render-motion-int]] and [[ref:sec-annex-d-render-motion-live]] for `FReach`, whose frames process the due runs at the time of the frame as the reference implementation does: `freach_counts`, `freach_done_quiet`, `freach_failed`, `freach_outro_pending`, `freach_finishRun_closure`, `freach_swept`, `freach_branch_gone`, `freach_item_waits`, `freach_pending_in_tree`, `freach_outro_in_tree`, `freach_tree_live`, `freach_pending_pos`, `freach_shown_no_group`, `freach_pending_runs`, `freach_group_leaving`, `freach_item_waits_leaving`, `freach_group_running` and `freach_flush_group_removed` ([[ref:sec-pausetransitions]], [[ref:transition.outro.wait]], [[ref:sec-outros]], [[ref:transition.outro.each-group]], [[ref:transition.outro.each-group-resume]], [[ref:transition.fn.error]]). The invariants that the theorems of those sections rest on (`reach_inv`, `reach_linv`, `reach_shape`, `reach_tri`, `reach_all`) are the parts of `freach_all` of [[ref:sec-annex-d-render-rows-091321]], and `reach_live` corresponds to `freach_live`. Each of these theorems follows from `freach_all` and the lemmas on the invariants in a few lines, as the `reach_*` theorems follow from the invariants of `Reach`.

### Generated tests {#sec-annex-d-render-rows-091321-doc-tests}

`tools/gen-lean-render-rows-09-13-21-tests.js` writes `tests/suite/90-formal-render-rows-09-13-21` with the models `motion-frames` and `motion-frames-ids`. Each test has a random template of nested `#if`, `#key`, keyed `#each` (with bodies of elements only) and `<svelte:element>` blocks, and random updates of their variables and frames every 16 ms, so that units are removed, selected again while they are being removed, and updated while they are being removed and then selected again. After the mount and after every step it checks:

- the shown elements: the elements of the output that are not inert and have no inert ancestor, in document order, equal `denL` of the current values. The top element of the content of a unit has an outro or no transition below it, and transitions are local, so these are the elements of units that are not being removed ([[ref:transition.outro.inert]]). The order is the order of `denL`, which the generator computes; the model does not give an order, so [[ref:each.keyed.order]] is checked against the definition of the selected content, not against the machine. The generator fails if the shown elements of the model differ from `denL`, as multisets, on any state (`kreach_proj`).
- the elements in the document, shown or being removed, with their local names, as the model gives them ([[ref:transition.outro.wait]], [[ref:transition.outro.each-group-resume]], [[ref:svelte-element.create]], [[ref:transition.svelte-element.replace]]).
- the identity of the DOM nodes: `motion-frames-ids` gives the instance number of every element in the document, which the machine never reuses. The test checks that an instance is the same DOM node in every step that lists it ([[ref:each.keyed.reuse]], [[ref:transition.outro.resume]]) and that a new instance is a DOM node it has not seen before ([[ref:key.change]], [[ref:svelte-element.tag-change]]).

A test cites a requirement only when its scenario exercises it. All 16 tests pass on the reference implementation. Removing every `in:`, `out:` and `transition:` directive from the components makes all 16 fail, and keying the each blocks by `Math.random()` makes the 10 tests with each blocks fail.

A defect of the specification found with this model is corrected: step 3.c of [[ref:sec-createsvelteelement]] passed a render closure for a falsy tag too, so that UpdateBranchSlot created a branch that creates an element with tag null, against [[ref:svelte-element.falsy]], and it paused the element of the old tag with outros when the tag changed from one String to another, against [[ref:transition.svelte-element.replace]] and [[ref:svelte-element.intro]]. The algorithm now selects no branch for a falsy tag, destroys the other branches at once for a String tag (the new parameter *immediate* of [[ref:sec-updatebranchslot]]) and creates the new element with IntrosEnabled false when it replaces one, as the reference does (`svelte-element.js` creates its `BranchManager` without transitions, and `branches.js` pauses an old branch only when no branch is selected). The model's update of a `<svelte:element>` (`dynUpd`) followed the requirements already.

### Simplifications {#sec-annex-d-render-rows-091321-doc-simplifications}

- `DocT`: the template has no `later` content and the body of every each block is made of elements only. The second condition is needed because the update of an each block resumes an item without updating its content (`eachUpd`), while ResumeEffect schedules the resumed effects whose dependencies changed ([[ref:reactivity.effect.resume]]): with `{#each xs as x (x)}<div out:fade>{#if b}<p></p>{/if}</div>{/each}`, removing the item, setting `b` to false and adding the item again leaves the `<p>` in the machine until the next flush, and the reference implementation removes it in the same flush. This is a defect of the machine, not of the specification.
- `KReach` excludes lists with duplicate keys ([[ref:each.key.duplicate]] is a runtime error after which the content is not specified).
- The theorems hold while the boundary has not failed.
- The translation `trL` has no attributes, no text, no key expression and no context pattern; `VarsT` is an oracle hypothesis on the evaluation of the expressions of the blocks: ToBoolean for `#if`, the list length for each blocks, ToBoolean and a String for `<svelte:element>` (so the theorems do not cover a truthy tag that is not a String, which is a runtime error in development mode when the element is created and is otherwise implementation-defined, [[ref:sec-createsvelteelement]] and Annex E), and a successful evaluation for `#key`.
- The shown content is compared as elements and tags. `Sh.el` carries the template id only, so the items of an each block have identical shown content: `projL` and `denL` do not see which item is where, nor DOM identity. DOM identity is covered by the step lemmas of [[ref:sec-annex-d-render-rows-091321-doc-reuse]] and by the generated tests.

### Not proved {#sec-annex-d-render-rows-091321-doc-not-proved}

- No simulation relates the units machine to the `#if` machine of [[ref:sec-annex-d-render-motion]]. Such a relation does not hold for nested blocks: when the content of an `#if` is selected again while it is being removed, `resumeBranch` of the `#if` machine does not update the blocks nested in it, so with `<p></p>{#if a}<div out:fade>{#if b}<span></span>{/if}</div>{/if}`, setting `a` and `b` to true, then `a` to false, `b` to false and `a` to true leaves the `<span>` in the `#if` machine, while the units machine and the reference implementation remove it ([[ref:reactivity.effect.resume]], [[ref:transition.outro.resume]]).
- The order of the units in the tree is not the order of the DOM nodes; `projL` orders the items of an each block by the list. That the nodes of units being removed stay in the document ([[ref:transition.outro.wait]]) is proved on the tree of the machine (`freach_pending_in_tree`, `freach_outro_in_tree`), but the tree is not connected to a DOM; their presence and the order of the DOM nodes ([[ref:each.keyed.order]]) are checked by the generated tests only.
- The reuse lemmas of [[ref:sec-annex-d-render-rows-091321-doc-reuse]] are not lifted to the blocks of the tree of a reachable state, and they say that the content of a kept unit is the update of its old content only at the level of the machine's element instances.

## The whole log of a dispatch with throwing handlers, read-only bindings against the external standards {#sec-annex-d-render-rows-1112-thr}

The files `SvelteRender/Rows1112Throw.lean`, `SvelteRender/Rows1112SpreadStop.lean` and `SvelteRender/Rows1112Covers.lean` close gaps of rows 11 and 12 that [[ref:sec-annex-d-render-rows-1112-all-not-proved]] and [[ref:sec-annex-d-render-rows-1112-not-proved]] list: the hypothesis of `full_log_imm` on throwing handlers, the hypothesis of `spread_dispatch` that no handler stops propagation, and `Covers` for read-only bindings that were checked only by tests. `SvelteRender/AxiomsRows1112Thr.lean`, `SvelteRender/AxiomsRows1112SpreadStop.lean` and `SvelteRender/AxiomsRows1112Covers.lean` list every theorem of these files under `#guard_msgs` ([[ref:sec-annex-d-lean-checking]]); all depend only on `propext`, `Classical.choice` and `Quot.sound`.

### The whole log with throwing handlers {#sec-annex-d-render-rows-1112-thr-log}

`rlogT E T` is the log that the requirements call for when the handlers for which `T` holds throw. It is `rlog` of [[ref:sec-annex-d-render-rows-1112-all-log]] with one change, taken from the last sentence of [[ref:event.delegate.managed-boundary]]: the first bubble-phase managed listener of a node that runs the delegated handlers whose boundary is that node (`lisLogT`) does not call its handler when one of those delegated handlers throws; the other calls are unchanged, the delegated handlers further out included ([[ref:event.delegate.errors]]). The algorithm side is the extended dispatch `xDispatch` of [[ref:sec-annex-d-render-bindings-events-ext]], in which a managed listener whose DispatchDelegated threw does not call its handler (step 1.a of [[ref:sec-addmanagedlistener]], step 15 of [[ref:sec-dispatchdelegated]]).

- `xsim_nostop` ([[ref:event.delegate.stop]]): on every path, with any handlers, throwing or not, the extended dispatch and the same dispatch in which no handler stops propagation (`noStopX`) are equal while no handler has stopped propagation, and make the same calls up to and including the first call that stops (`stopPropagation()` or `stopImmediatePropagation()`). It is a simulation (`XS`) over every operation of the extended dispatch.
- `after_stop_local` ([[ref:event.delegate.stop]], [[ref:event.delegate.stop-managed]]): on every path, with any handlers, every call after the first call `c` that stops propagation is made at the node of `c` in the phase of `c` (the stop propagation flag is never cleared and every later node is skipped).
- `nostop_log_thr` ([[ref:event.delegate.managed-boundary]], [[ref:event.delegate.errors]] and the requirements of `full_log_nostop`): on every path that satisfies `NoGlobalSkip`, when no handler stops propagation, the calls of the extended dispatch with any throwing handlers are exactly `rlogT`. It goes through `tpdispatch`, the dispatch without stops with throwing handlers (`xDispatch_tp`, a simulation in which the List errors of step 12 of DispatchDelegated holds exactly the values thrown by the delegated handlers of the walk), and `talgo_log`.
- `full_log_thr` ([[ref:event.delegate.stop]], [[ref:event.delegate.stop-managed]], [[ref:event.delegate.managed-boundary]], [[ref:event.delegate.errors]]): on every path that satisfies `NoGlobalSkip` (any number of delegation roots, nested applications, capture and bubble listeners, native, managed and root listeners, `disabled` elements, the global nodes), for any handlers that stop, stop immediately or throw, either the calls are `rlogT` and none stops, or the calls up to and including the first call `c` that stops are those of `rlogT`, every later call is made by a listener of the node of `c` in its phase, and there is none when `c` stopped immediate propagation. It has no hypothesis on throwing handlers or managed listeners.
- `rlogT_noThrow`, `rlogT_noManaged` and `rlogT_eq_rlog`: `rlogT` is `rlog` when no handler throws or no node has a bubble-phase managed listener of the type, so `full_log_thr` contains `full_log_imm`.

### Spread and forwarded handlers with stops {#sec-annex-d-render-rows-1112-thr-spread}

- `log_src_any` ([[ref:sec-event-delegation]]): in every dispatch, whatever handlers stop propagation, a managed call is of a managed listener of the type on its node and a delegated call is of the delegated handler of the type of its node (`log_src` without its hypothesis that no handler stops).
- `spread_calls_current` ([[ref:event.spread.handler]], [[ref:event.spread.update]]): on an element with spread event handlers (`spreadNode`), with any handlers that stop propagation, every call on the element other than a native listener's is of the current value of the key, which is not nullish.
- `forward_only_current` ([[ref:event.component.forward]]): the same for the function forwarded through rest props by `forward_handler`.

### Read-only bindings against readings of the external standards {#sec-annex-d-render-rows-1112-thr-covers}

`SvelteRender/Rows1112Covers.lean` checks the event tables of read-only bindings that [[ref:sec-annex-d-render-rows-1112-not-proved]] left open against readings of the external standards, cited at each definition, and states the result on the machines of the earlier files: the reactivity machine of read-only bindings (`RM`, `RReach` of [[ref:sec-annex-d-render-rows-1112-readonly]]) and the machine of dimension bindings (`dimRun`, `dimSets` of [[ref:sec-annex-d-render-bindings-events-ext]]). The hosts are readings, not formalizations of those standards, and no test runs them: jsdom implements neither media loading, layout nor Resize Observer.

- `stale_reachable` ([[ref:sec-bind-runtime-read-only]], [[ref:bind.readonly.initial]], [[ref:bind.media.event-table]]): on `RM`, when [[Equals]] of the bound state relates only identical values (`StrictSrc`, which holds when the graph gives none, `strictSrc_of_none`) and a change from `p0` to `p'` fires no event of the table while the converted values differ (`Uncovered`), the setup with `p0`, the change and the dispatch of its events reach a state with no queued event in which the bound value does not agree with the property. So the agreement of `ro_machine_quiescent` is not an invariant of the reachable states of such a binding. It is instantiated for every program on the machine with the binding and host below: `naturalHeight_stale_reachable` ([[ref:bind.natural-size]]: an image that becomes broken fires `error`, `naturalHeight_not_covers`), `paused_stale_reachable` ([[ref:bind.media.paused]]) and `dpr_stale_reachable` ([[ref:svelte-window.bind.device-pixel-ratio]]).
- `pausedHTML`, `paused_reload_uncovered`, `paused_not_covers_html` ([[ref:bind.media.paused]]): the transitions of `paused` in HTML include the media element load algorithm, which sets `paused` to true without a `pause` event (it queues `abort`, `emptied` and `timeupdate`); the binding listens to `play`, `pause` and `canplay`, so no choice among HTML's events covers it, and the bound value stays false until a `canplay` of the new resource, and for good when the new resource fails to load. `pausedHost` is one resolution of `pausedHTML` (`pausedHost_html`), and `paused_stale_reachable` assumes of the host only this transition. The host of `pausedMB` in [[ref:sec-annex-d-render-rows-1112-all]] queues a listened event for every change of `paused` (its `host` step), so `paused_shows_after_flush` holds of a host without the load algorithm; that host is not faithful to HTML.
- `innerWidth_covers`, `innerHeight_covers`, `innerWidth_agrees`, `innerHeight_agrees` ([[ref:svelte-window.bind.readonly]]): against the resize steps of CSSOM View (`resize` when the viewport size changes), and so, through `ro_machine_quiescent`, in every reachable state of every program that does not write the bound value with no `resize` queued, the bound value agrees with the viewport size. `dpr_uncovered`, `dpr_not_covers`: a change of `devicePixelRatio` with the same viewport size (a window moved to a screen of another pixel density) fires no `resize`.
- Dimension bindings ([[ref:bind.dimensions.element-size]], [[ref:bind.dimensions.resize-observer]]): `roHost` reports a box option when the observed size of its box changes, with the display type of the element (a non-replaced inline element has empty observed boxes, and `clientWidth` 0) and the device pixel ratio; `roSteps` gives the steps of `dimRun` for a sequence of boxes (each change is a resize followed by the reports of the observers). `dim_tracks` shows that when every change of a value between boxes of a set is reported by the observer of the binding, after every sequence of such boxes the last value that `dimSets` assigns is that of the current box (`elementSize_tracks`, `entry_tracks`). Instances: `offsetWidth_tracks_block` (elements that are not inline), `clientWidth_tracks_fixed_gutter` (elements that are not inline whose scrollbar and borders keep their total width), and `borderBoxSize_tracks`, `contentBoxSize_tracks`, `devicePixelContentBoxSize_tracks` (the last entry is the current observed box; for these the bound value is the entry, so this says only that the machine assigns the last report and that Resize Observer reports every change of its box, including a change of the pixel ratio for `device-pixel-content-box`). Sequences after which it is not: `clientWidth_scrollbar_stale` (a vertical scrollbar that appears takes its width from the content box and leaves the border box, so the `border-box` observer reports nothing while `clientWidth` changes; `clientWidth_scrollbar_uncovered`, `clientWidth_not_covers`), `offsetWidth_inline_stale` (the text of an inline element grows: `offsetWidth` changes and nothing is observed; `offsetWidth_inline_uncovered`, `offsetWidth_not_covers`) and `contentRect_padding_stale` (a change of the left padding moves `contentRect.x` and leaves the content box; `contentRect_padding_uncovered`, `contentRect_not_covers`). Widths only; the heights are the same with the other axis.

### Generated tests {#sec-annex-d-render-rows-1112-thr-tests}

`tools/gen-lean-render-rows-11-12-thr-tests.js` writes `tests/suite/90-formal-render-rows-11-12-thr`:

- `thr-NNN`: the paths of `log-NNN` of [[ref:sec-annex-d-render-rows-1112-all-tests]] with exactly one handler that throws, most often a delegated handler below an element with a bubble-phase managed listener, and handlers that call `stopPropagation()` or `stopImmediatePropagation()`; paths on which a native or managed listener stops propagation before a bubble-phase managed listener of its node are generated too. A click on the innermost element: the handlers called, as `xDispatch` computes them through `lake env lean`, and the exception reported when the throwing handler ran (cited as [[ref:event.delegate.errors]] for a delegated handler and [[ref:sec-addmanagedlistener]] for a managed listener; for a native listener the report is the host's). The generator checks in Lean that the path satisfies `NoGlobalSkip` and checks the calls against `rlogT` as `full_log_thr` states (prefix, node and phase after the first stop, nothing after `stopImmediatePropagation()`).
- `fwdstop-NNN`: a component that spreads its rest props onto an element containing the target; the parent changes the forwarded `onclick` (one of three functions or undefined); the forwarded functions and the handler of the target may call `stopPropagation()`. Expected values are computed in JavaScript from the conclusions of `forward_only_current`, `spread_calls_current`, `spread_dispatch` and [[ref:event.delegate.stop]]. They are not evaluated in Lean, and the header of these tests says so.

All pass against the reference implementation.

### Simplifications {#sec-annex-d-render-rows-1112-thr-simplifications}

- The dispatch model is that of [[ref:sec-annex-d-render-bindings-events-ext]]: listeners are fixed during a dispatch, the path is fixed when it starts, and whether a handler stops, stops immediately or throws is a parameter of the handler, not of the call.
- `rlogT` decides whether a managed listener calls its handler from the delegated handlers of its whole walk; after a native or managed listener of the same node stopped propagation, the walk runs at most one delegated handler (`stopped_entry_one`), so `rlogT` describes the calls only up to the first call that stops, as `full_log_thr` states.
- The hosts of `Rows1112Covers.lean` are readings of HTML, CSSOM View, CSS Overflow and Resize Observer, with integer pixels and one axis. The display types are block-level and non-replaced inline only (`display: none`, `contents`, replaced inline elements and SVG are not modelled), the observers report once per change of the box (Resize Observer gathers once per rendering opportunity, and several changes in one frame are one report), the first observation that Resize Observer makes when observation starts is not modelled (a resize observer binding assigns nothing until a change), and `offsetWidth` is the border box also for an inline element.
- `stale_reachable` starts from a setup in which the bound value is the converted property; for `bind:paused` (which assigns at setup only for a nullish bound value) and the resize observer bindings this is one of the setups.

### Not proved {#sec-annex-d-render-rows-1112-thr-not-proved}

- The calls after the first call that stops are located (node and phase) but not given exactly: in particular, on a path with a native listener that stops before a bubble-phase managed listener of its node (`native_stop_example`), the corrected [[ref:event.delegate.managed-boundary]] is not stated as a log.
- `full_log_thr` keeps `NoGlobalSkip`; on other paths `full_log_skip` gives the calls without stops only.
- `Covers` is still not discharged for `currentTime`, `buffered`, `seekable`, `played`, `outerWidth` and `outerHeight`: their events are periodic (`timeupdate` every 15 to 250 ms during playback, `progress`) or the external standards name no event for their changes, so the bound value lags between events; and the hosts of `innerWidth`, `innerHeight`, `online`, `fullscreenElement`, `pointerLockElement` and `visibilityState` remain readings.
- On the side of the binding effects, the stale states of `paused_stale_reachable` are on the read side (`RM`); that `paused_shows_after_flush` fails on the composed system of `pausedMB` with a host that runs the load algorithm (the element is not written back, since the binding effect does not depend on the element) is not proved, because a flush of D.1 cannot be evaluated.
- The heights (`clientHeight`, `offsetHeight` and the block sizes of the entries) have no theorem of their own; they are the same with the other axis.
- `spread_calls_current` keeps the hypothesis that the element has no other delegated handler or managed listener of the type, and forwarding is still stated on the filter `restOf`, not on the component model.
- The binding effects of row 11 are as in [[ref:sec-annex-d-render-rows-1112-all-not-proved]]: the reachable-state and completed-flush hypotheses are not shown to be met by a run of the machine, the setup is not a step of the binding effect, and `render` is not connected to the binding effects beyond the bound property.

## The command `render-options` {#sec-annex-d-render-rows-options-command}

`SvelteRender/RowsOptionsCommand.lean` defines `svelte-model render-options`: the input of `render` with a `compileOptions` object (`namespace`: `"html"`, `"svg"` or `"mathml"`; `preserveWhitespace`: a Boolean), every component lowered with `lowerComponentCo` of these options ([[ref:sec-annex-d-render-rows-options]]), and the steps of `render` on the result. The steps are `runRenderWith`, the body of `Cmd.runRender` with the lowering as a parameter; `runRender_eq` proves by `rfl` that `render` is `runRenderWith` with `Unify.lowerComponent`, so the two commands cannot drift apart without breaking the build, and `runRenderCo_default` proves that `render-options` without compile options computes what `render` computes (`lowerComponentCo_default`). `SvelteRender/AxiomsRowsOptionsCommand.lean` audits both. The theorems `lowerCo_preserve` and `lowerCo_namespace` are about the lowering that the command runs. The command adds no theorem about the created DOM.

`node tools/gen-lean-render-options-tests.js` writes `tests/suite/90-formal-render-options` (registered as `render-options` in `tools/check-lean-tests.js`), 20 tests compiled with the `compileOptions` of the program. They read only the child nodes of `<output>`, the `namespaceURI` of its elements and their identity across steps:

- `pw-NNN`: text, comments, expression tags and elements in `p`, `div` and `pre` and at the edges of the fragment. With `preserveWhitespace: true` they cite [[ref:options.preserve-whitespace]] and [[ref:markup.whitespace.preserve-option]]; with `false`, the rules of CleanFragmentNodes that they exercise ([[ref:markup.whitespace.trim-edges]], [[ref:markup.whitespace.collapse-between]], and in `pre` [[ref:markup.whitespace.pre]] and [[ref:markup.whitespace.pre-newline]]); a child whose `<svelte:options preserveWhitespace={false}>` wins cites [[ref:options.combine.element-wins]]. The elements kept across steps are cited by [[ref:markup.expression-tag.update]]. Client and hydrate.
- `ns-NNN`: a child component compiled with `namespace: "svg"`, `"mathml"` or `"html"`, with regular elements, `svelte:element` and if blocks at its root, in an element of that namespace or in a `div`, and a child whose `<svelte:options namespace="html">` wins ([[ref:options.namespace]], [[ref:ns.option]], [[ref:ns.root-inferred]], [[ref:svelte-element.ns.option]], [[ref:svelte-element.ns.mathml]], [[ref:options.combine.element-wins]]; elements kept across steps: [[ref:attr.runtime.update]], [[ref:svelte-element.tag-same]], [[ref:if.update.same-branch]]). Client only, as in [[ref:sec-annex-d-render-unify]].

Against the reference (5.59.2), 4 of the 30 runs fail, all expected failures:

- `ns-005`, `ns-008`: `svelte:element` with the compile option `namespace: "mathml"` is created in the SVG namespace by the client; the known defect of [[ref:svelte-element.ns.mathml]] ([[ref:sec-annex-f-element-mathml]]), reached through the compile option.
- `pw-009` (client and hydrate): `<pre>` whose content starts with a line feed, a comment and another line feed. The client throws while mounting. A defect of the reference ([[ref:sec-annex-f-pre-newline-comment]]): `clean_nodes` drops the first text node `"\n"` after the comment is removed, so the template is `` <pre>\n<i></i></pre> ``, whose line feed the HTML parser drops ([[ref:markup.whitespace.pre-newline]]). The server output `<pre>\n<i>1</i></pre>` loses the same line feed when parsed ([[ref:markup.whitespace.server]]).

The model found a defect of the specification, now corrected: step 2.b.i of InferFragmentNamespace ([[ref:sec-inferfragmentnamespace]]) classified a `svelte:element` by its tag name, so a `svelte:element` was neither SVG nor MathML and a root fragment with `<rect/>` and a `svelte:element`, compiled with `namespace: "svg"`, was HTML, which contradicted [[ref:options.namespace]] ("a root fragment whose elements do not determine a namespace themselves is created in it"). The reference classifies a `svelte:element` by its static namespace (`metadata.svg`, which at the root is the `namespace` option or an `xmlns` attribute), and so does the corrected step and [[ref:ns.root-inferred]]. The lowering follows it (`seClsOf`, from the `namespace` option or a text `xmlns` attribute), and `ns-000` and `ns-006`, which failed before, pass.

Not done: no theorem states the namespace of a regular element of a root fragment under the compile option `namespace`.

## Collections, truthiness and keys of each blocks {#sec-annex-d-render-pkg-09-control-flow-05}

`SvelteRender/Pkg09ControlFlow05Values.lean` defines a second concrete oracle, `oracle`, for the values that chapter 09 distinguishes, and `Pkg09ControlFlow05Collections.lean`, `Pkg09ControlFlow05Blocks.lean` and `Pkg09ControlFlow05Keyed.lean` prove the requirements on collections, tests and keys for `rNode`, `mNode` and `uNode`, the functions of `render`, `mount` and `update`. `Pkg09ControlFlow05Axioms.lean` audits every theorem; `Pkg09ControlFlow05Examples.lean` has build-time checks and examples that satisfy the hypotheses.

### Definitions {#sec-annex-d-render-pkg-09-control-flow-05-defs}

- `JV`: undefined, null, Booleans, Numbers (`JNum`: `NaN`, infinities, `-0`, exact rationals, where 0 is `+0`), BigInts, Strings as lists of UTF-16 code units, Symbols, and objects with an identity: arrays (optionally with an own `@@iterator` property), Sets, Maps, objects with data properties and optionally an iterator, functions, and state proxies.
- `toBool`, `strictEq`, `sameValueZero`, `toLength`, `prop`, `isArray`, `iteratorOf`, `arrayFrom` and `readArrayLike` are the operations of ECMA-262 on them. An iterator (`JIter`) is the sequence of the results of its calls of `next`, with a proof that it ends; `JIter.run` is the loop of `Array.from`.
- `devCtx O E`: the operations of rendering in development mode, for every oracle. A key expression marked by `markKey` is evaluated twice in succession (`keyTwice`), and each_key_volatile is thrown when the values are not IsStrictlyEqual (step 3.d.iii of [[ref:sec-createeachblock]]).
- `eachHead`, `mountItems`, `updateItems`: the parts of `mNode` and `uNode` for an each block before and after the check of the keys (`mNode_each`, `uNode_each`).
- `isKeyed` is IsKeyedEachBlock ([[ref:sec-iskeyedeachblock]]); `prepL` removes the keys of blocks that are not keyed from the lowered program, and marks the others in development mode.

### Theorems {#sec-annex-d-render-pkg-09-control-flow-05-theorems}

- `list_eq`: the list of an each block is that of EachCollectionToList. `list_isArray`, `list_array_own` ([[ref:each.collection.array]]), `list_nullish` ([[ref:each.collection.nullish]]), `list_iterable`, `list_iterable_throw`, `list_set`, `list_map`, `list_string`, `list_string_chars` ([[ref:each.collection.iterable]]), `list_arrayLike`, `list_arrayLike_any`, `list_arrayLike_throw` ([[ref:each.collection.array-like]]) and `list_other` ([[ref:each.collection.other]]) give it for each class of values; `collection_cases` shows that the classes cover every value.
- `toBool_false_iff`, `if_truthiness_render`, `if_truthiness_mount`, `if_truthiness_update` ([[ref:if.truthiness]]): the block shows its consequent exactly when the value of the test is not one of the eight falsy values.
- `each_key_duplicate` ([[ref:each.key.duplicate]]), for every oracle and both modes: two SameValueZero keys at different positions make the mount and every update throw each_key_duplicate, and otherwise the block goes on to its items.
- `each_key_volatile`, `each_key_dev` ([[ref:each.key.volatile]]), for every oracle: in development mode a key that is not stable for some element gives each_key_volatile, before any each_key_duplicate.
- `isKeyed_ref`: for every syntax oracle, `isKeyed` holds exactly when there is a key expression that is not a reference to the index, in parentheses or TypeScript wrappers. `isKeyed_iff`, `lower_each`, `unkeyed_lower` ([[ref:each.keyed-determination]]): a block that is not keyed gives the same running program as the block without the key expression. `index_key_unkeyed`: a key that is the index changes no result of the runtime even where it is kept.

In the static model, `SvelteStatic.isKeyedEachBlock` decides IsKeyedEachBlock with the same shapes for [[ref:each.key-without-as]].

### The command `each-values` and generated tests {#sec-annex-d-render-pkg-09-control-flow-05-tests}

`svelte-model each-values` runs the steps of a program with these values, in production or development mode. `tools/lean-packages/09-control-flow-05.js` writes `tests/suite/90-formal-pkg-09-control-flow-05` (84 tests): the DOM, the identity of the elements and the error at which a run ends, at the step at which the model has it. For keys with TypeScript wrappers or comments, a syntax table gives the shapes of the key. All pass against the reference implementation. Tests whose first collection the server of the reference lists differently ([[ref:sec-annex-f-each-server-collection]]) run in client mode only.

### Simplifications {#sec-annex-d-render-pkg-09-control-flow-05-simplifications}

- Arithmetic on numbers is exact. StringToNumber is defined for decimal integers; other texts are `NaN`.
- The contents of an object are part of its value and are not mutated; properties are data properties. Endless iterators are not values of the model.
- The heap after the evaluation of an expression is discarded, as in the rest of the model, except between the two evaluations of a key in development mode; so an effect of a key expression on the key of the next element is not modelled.
- The scopes and the keys of all elements are computed before the content of the items is instantiated. So when the content of an earlier item throws and a later key is not stable, the model gives each_key_volatile, where the algorithm of [[ref:sec-createeachblock]] gives the exception of the content; for each_key_duplicate the spec leaves this order implementation-defined.
- `document.all`, which ToBoolean converts to false, is not a value of the model.

## Text-only attribute values {#sec-annex-d-render-text-values}

`SvelteRender/Pkg02Markup02.lean` composes `Build.construct`, the lowering `Lower.avalOf` and EvaluateAttributeValue (`attrValue`, used by the client and server models). `text_value_at` ([[ref:attr.eval.text]]): a text-only attribute of an element, component or special element at any depth of a component evaluates to the String DecodeCharacterReferences(raw, true) of the text that follows its name and `=` in the source text, without its quotes (`ValueAt`), in every scope. `text_value`: for every item with a text-only value, of every element, component or special element at any depth of a component, the value evaluates to the String DecodeCharacterReferences(raw, true) of its source text, in every scope and for every JavaScript. `text_attribute`: an ordinary attribute with such a value has that String as its content attribute. The command `charref` gives, for each element of a component, its texts and the values of its attributes, evaluated with `attrValue`.

## Delegation roots in a document {#sec-annex-d-lean-pkg-12-events-01}

The modules `SvelteRender/Pkg12Events01*.lean` (package 12-events-01) model a document with several delegation roots ([[ref:sec-delegation-roots]]) and the dispatch of events in it ([[ref:sec-dispatching-delegated-handlers]]). `BindEventsDispatch.lean` takes the event path and its delegation listeners as inputs, and every listener sees the whole path. Here both follow from the operations that produced the document. `svelte-model event-document` runs the definitions below; `tools/lean-packages/12-events-01.js` generates `90-formal-pkg-12-events-01` from it.

**Definitions.**

- `Doc` is a document: nodes with a parent or, for a ShadowRoot, a host; their listeners in order, delegated handlers and `disabled` property; the registered event types; the targets of the live delegation roots. `step` performs one operation (`Op`): creating, moving and removing elements, `attachShadow`, `addEventListener`, AddManagedListener, SetDelegatedHandler, CreateDelegationRoot and its cleanup. `Reach d` says that operations produce `d` from the empty document.
- `eventPath` is the event path of the DOM for a composed or not composed event; `composedPath` follows the algorithm of the DOM standard with its hidden-subtree levels; `tgtAt` is the retargeted `event.target`.
- `ddel` is DispatchDelegated ([[ref:sec-dispatchdelegated]]). [[DelegationHandledAt]] and [[DelegationStoppedAt]] hold nodes, and step 7.e is performed only when the node of the slot is on the path that the boundary sees. `dispatch` is one dispatch, from the slots that the previous dispatch of the same Event object left. A handler can stop propagation, call `stopImmediatePropagation()` and throw (`Eff`).

**Theorems.** They hold for every document that satisfies `Reach`. `NoStop` says that no handler on the path stops propagation.

- `composedPath_eq`, `ddel_cases`: without a slot in a closed tree, a listener sees the entries after the last closed shadow root before its node, and DispatchDelegated does nothing, only records its boundary, or walks from one computed index to the boundary.
- `event_path_order` ([[ref:event.delegate.path-order]]): the nodes of the delegated calls form a sublist of the event path, whose nodes are distinct, whatever the handlers do and whatever the slots hold.
- `once_below_root`, `nested_roots` ([[ref:event.delegate.nested-roots]]), `shadow_root` ([[ref:event.delegate.shadow-root]]): without stops, the handler of every element of the path that lies in a mount target other than the global document runs exactly once, across any number of delegation roots and of open and closed shadow roots.
- `outside_root`, `outside_root_moved` ([[ref:event.delegate.outside-root]]): the same for an event dispatched on an element anywhere in the tree of the document, as long as a component is mounted.
- `late_listens`, `late_registration` ([[ref:event.delegate.late-registration]]): every live root and the document listen for every registered type, in whatever order types were registered and roots created and removed; a handler that is set later runs.
- `reached_clean`, `redispatch` ([[ref:event.delegate.redispatch]]): a dispatch that reaches the document unstopped leaves [[DelegationHandledAt]] empty or at the document or the Window, and the next dispatch of the object then runs the handlers in mount targets as for a new event.
- `root_listener_after`, `root_listener_before` ([[ref:event.delegate.root-listener-order]]): a listener that user code adds to the mount target runs after the delegated handlers when the type was registered before, and before those that the target runs when it is registered later, whatever operations follow while the node stays a mount target.

`Pkg12Events01Stop.lean` states these results without `NoStop`:

- `dispatch_cut` ([[ref:event.delegate.stop]]): a dispatch and the one in which the same handlers stop nothing make the same calls up to and including the first one that stops propagation.
- `once_or_stopped`, `shadow_root_any`, `late_registration_any`: the handler runs exactly once, or it was stopped before (`StoppedBefore`: by a listener, or by the delegated handler of a node nearer to the target). `outside_root_any`: only a native or managed listener can prevent the handler of the target.
- `once_in_document` ([[ref:event.delegate.late-registration]]): the same for a component whose mount target is the global document, when no listener inside it runs delegated handlers.
- `user_after`, `user_before` ([[ref:event.delegate.root-listener-order]]): after a call of a listener that user code added to the mount target when the type was registered, no delegated handler of a node nearer to the target runs; before the call of one that was added earlier than the type was registered, only boundaries inside the mount target have run delegated handlers.

`Pkg12Events01Examples.lean` applies each theorem to a concrete page, and shows cases in which a handler runs twice or not at all: `slot_twice`, `document_target`, `redispatch_unreached`, `redispatch_moved` and `closed_moved`; `inner_boundary_first` shows delegated handlers that run before a listener added before the type was registered.

**Simplifications.** No node is assigned to a slot. Handlers do not change the document during a dispatch. Each `addEventListener` adds a new listener, and a managed listener for a `pointer`, `touch` or `wheel` type is added at once. The content of a component is created by single operations before its root. There is one document. ActiveReaction, `currentTarget`, the arguments of the handlers and the reporting of exceptions are not part of this model.

## Each blocks with an else fragment on the fake clock {#sec-annex-d-render-else-animate}

`Pkg13Transitions01Else.lean` of SvelteRender extends the templates of [[ref:sec-annex-d-render-motion-units]] with the `{:else}` fragment of each blocks (`ENode`). `lower` translates an each block with an `{:else}` fragment to the each block followed by an `#if` block on a variable that holds whether the list is empty and that is written together with the list, so that the whole machine applies ([[ref:each.fallback]], [[ref:each.fallback.resume-outro]]). The subcommand `motion-else` runs it.

- `run_strip`: the machine reads an animate directive only of an element that is the only node of the body of an each block: for every program and every sequence of flushes, animation frames and resolutions, the state is the same without the other ones.
- `else_animate_no_effect`: the second sentence of [[ref:animate.else-fallback]]: the state of the client, with the whole log, is the same with and without the animate directives of the elements of `{:else}` fragments (`dropElseL`).

**Simplifications.** Those of [[ref:sec-annex-d-render-motion-units]]; the position of an `{:else}` fragment relative to items that are being removed is not modelled. The generated tests (`else-run-*`) do not write a second non-empty list while the `{:else}` fragment is outroing ([[ref:sec-annex-f-each-else-outro-again]]).

## Values of element directives {#sec-annex-d-render-element-directives}

`SvelteRender/Pkg14ElementDirectives01.lean`, `...Trace.lean` and `...Command.lean` (package 14-element-directives-01).

**Definitions.** `evalSeq` evaluates the operands of a sequence expression in order; `SeqLaw O syn` says that the runtime oracle evaluates a sequence expression in this way (ECMA-262, the comma operator). `actionRef`, `callAction` and `applyAction` are the action reference and step 1.a of [[ref:sec-applyaction]]; `applyAttachment` is the call of [[ref:sec-applyattachment]] on mount. `traceOracle` is the tiny expression language with sequence expressions and a log.

**Theorems.**

- `seq_value`, `seq_throws`, `use_sequence`, `attach_sequence`, `class_sequence`, `style_sequence`: the value of the last operand is used, after the evaluation of the others ([[ref:use.sequence]], [[ref:attach.element.sequence]], [[ref:class.sequence]], [[ref:style.sequence]]).
- `action_reads`, `action_innermost`, `each_action`, `snippet_action`, `const_action`: the run-time half of [[ref:use.name.scope]], on `itemScope`, `snippetScope` and `fragScope`.
- `traceLaw`: the oracle that the command runs has the law `SeqLaw`, for every text.

**Simplifications.** Only the application on mount is modeled: no effects, updates, teardown or tracking. The model leaves the this value of an action whose name has no separator undefined; it is implementation-defined, as is the number of evaluations of the values of `class:` and `style:` directives, so the generated tests do not depend on them.

**Command.** `svelte-model directive-values` reads abstract syntax and the values of the bindings of the script, and writes for each element its attributes, the logged evaluations and the logged calls.

## Listeners of a page {#sec-annex-d-lean-pkg-12-events-02}

The modules `SvelteRender/Pkg12Events02*.lean` (package 12-events-02) model what an event handler receives and under which listener options it runs. The document and the dispatch are those of [[ref:sec-annex-d-lean-pkg-12-events-01]]; here the listeners and the delegated handlers are the result of event attributes, spread attributes, `on` and `addEventListener`, and the this value and the arguments are passed along by every step. `svelte-model event-page` runs the definitions below; `tools/lean-packages/12-events-02.js` generates `90-formal-pkg-12-events-02` from it.

**Definitions.**

- `Page` is a document (`Doc`) with the `passive` option of each listener and the merged objects of the elements with spread attributes. `pstep` performs one operation (`POp`): changes of the tree, CreateDelegationRoot and its cleanup, AttachEventAttribute ([[ref:sec-attacheventattribute]]), ApplySpreadEventHandler ([[ref:sec-applyspreadeventhandler]]), `on` and `addEventListener`. `PReach D` says that operations produce `D`.
- `HFn` is a handler function: a value, the function F of CreateHandlerFunction ([[ref:sec-createhandlerfunction]]), which evaluates its expression at each call, or the function that reads the current value of a key of the merged object. `callFn` calls it with a this value and arguments and gives the resulting call of a function of user code. `Src` records where a handler comes from.
- `xdispatch` is one dispatch, with the listener callbacks `callback` (AddManagedListener, [[ref:sec-addmanagedlistener]]) and `xddel` (DispatchDelegated, [[ref:sec-dispatchdelegated]]). Its result has the calls of functions of user code (`UCall`) and `event.defaultPrevented`; `preventDefault()` has no effect in a passive listener. `defaultPassive` is the default passive value of the DOM. `Page.run` is the dispatch on a page.
- `Invoked` says that the DOM invokes a listener in the bubble phase; `reached` is the state at that time.

**Theorems.** They hold for every page that satisfies `PReach`, every event and target, and whatever the handlers do.

- `preach_inv`: every listener and every delegated handler has the type, the phase and the option that its source gives. `xdispatch_base`: the calls of handler functions are those of `dispatch`. `calls_eq`: the calls of functions of user code are the calls of handler functions whose value is a function.
- `every_call`, `handler_this` ([[ref:event.handler.this-and-arguments]]), `delegate_this` ([[ref:event.delegate.this]]), `spread_this` ([[ref:event.spread.this-and-arguments]]): the this value is the element, or the node of the special element, that has the handler, and the event is the only argument.
- `attribute_value`, `spread_value` with `merged_last`, `delegate_value`: the function called is the value of the handler expression with which the attribute was attached to the element, or the value of the last update of the key of the merged object.
- `managed_first`, `managed_later` ([[ref:event.delegate.managed-boundary]]): the exact calls that a bubble-phase managed listener adds. The first one of a node runs the delegated handlers that are left, and later ones none. `managed_later_done`: when propagation is not stopped, nothing was left for the later ones, unless the node is the document or the Window.
- `stop_managed_none`, `stop_managed_others` ([[ref:event.delegate.stop-managed]]): no managed handler of the node after a delegated handler stopped propagation; after a managed handler that stops propagation, exactly the later listeners of its node.
- `after_native`, `after_native_root` ([[ref:event.delegate.after-native]]): the native listeners called before and after a delegated handler.
- `attach_passive`, `root_listens` ([[ref:event.attach.passive]]), `spread_passive`, `spread_touch_delegated` ([[ref:event.spread.passive]]): the `passive` option of the listener that runs each handler. `touch_not_canceled`: which handlers can cancel a `touchstart` or `touchmove` event.
- `Pkg12Events02Examples.lean`: the hypotheses are satisfiable. `on_not_passive`: a delegated handler that a listener added with `on` runs is not run by a passive listener.

**Simplifications.** JavaScript is not formalized: a function is an opaque value with given effects (stop, throw, `preventDefault()`), a handler expression has one value during a dispatch, and handlers do not change the page. The delay of the listeners for the pointer, touch and wheel types, the removal of the listeners of event attributes when their element is destroyed, and ActiveReaction and ActiveEffect are not modeled. An element assigned to a slot of a closed shadow tree has no slot in the model. The theorems about the order of managed listeners (`managed_first`, `managed_later`) are about an Event object that has not been dispatched before.

## Function references and global transitions {#sec-annex-d-render-transition-source}

`Pkg13Transitions02*.lean` of SvelteRender, with the subcommand `transition-source`: it reads the abstract syntax of a component, gives for each directive its function reference, the value of the reference and the calls of a configuration request, and runs the template of the component on the machine of [[ref:sec-annex-d-render-motion-units]].

**Definitions.** `functionRef` builds the expression of [[ref:transition.name.member]] (an identifier with property accesses); `evalRef` evaluates it with short-circuiting; `requestConfig` is a configuration request. `isGlobal`, `dirOf` and `lowerTemplate` give the managers and the template of the machine from the source. `Holds l b m` says that the content *l* has the manager *m*, inside a scoping block of *l* if *b*.

**Theorems.**

- `splitName_iff`, `functionRef_parts`, `access_dot_iff`, `evalRef_functionRef`, `request_calls`: [[ref:transition.name.member]] for every name.
- `isGlobal_iff`, `dirOf_spec`, `schedules_iff`, `transitionsOf_iff`: which intros and outros are played ([[ref:transition.modifier.global]], [[ref:transition.modifier.local]]).
- `template_modifiers`, `template_onlyGlobal`: the template of the machine does not depend on modifiers other than `global`.

**Simplifications.** The machine takes blocks without `{:else}`, keyed each blocks and elements whose `id` is `e` and a number. Arguments of a call are shown as strings.

## Component name expressions {#sec-annex-d-render-pkg-15-components-03}

The modules `SvelteStatic/Pkg15Components03*.lean` and `SvelteRender/Pkg15Components03*.lean` (package 15-components-03) model the component that a component element denotes, and static and dynamic component elements. The subcommand `component-names` runs them.

**Definitions.**

- Static half: `rootName` and `pathOf` split a component name into its root and its property names. `reactiveBinding` and the relation `Ordinary` are the reactive and ordinary bindings, and `isDynamic` is IsDynamicComponentElement ([[ref:sec-isdynamiccomponentelement]]), with the mode of `determineMode`.
- `RP` is a program that reads signals (Get, which records a dependency) and plain variables (which records none), and `Blocks` is a graph of block effects with such programs on the machine of Annex D.1.
- `evalName` evaluates a component name expression through a host for the scope of the element (`scopeOf`), the global object and the signals of the properties of state proxies (`World`).
- `Program`, `mount`, `performAll`: the component elements of a component are instantiated, variables are assigned, flushes run. A static element evaluates its expression at `mount`; a dynamic one has a block effect, and each run of it evaluates the expression and performs UpdateBranchSlot (`switch`).
- `Frag`: the component elements of one fragment (the root, a branch of an if block, the content of a key block) with its gate, which tells whether the blocks around it render it and with which keys. `Frag.render` is a flush: it creates, keeps or destroys the instance of the fragment; `Frag.performAll` runs assignments and flushes.

**Theorems.**

- `component_innermost`, `scopeOf_find`, `capitalized`: [[ref:component.name.capitalized]]; `name_parts`, `dotted`: [[ref:component.name.dotted]], for every number of property names.
- `unresolved_global`, `unresolved_throws`, and, for "This is not a compile error", `unresolved_harmless`, `check_drop` and `unresolved_accepted`: [[ref:component.name.unresolved]].
- `isDynamic_iff`, `reactive_iff`: the algorithm decides the conditions in the words of the specification. `let_static`, `component_non_reactive`, `static_never_switches`, `let_never_switches`: [[ref:component.dynamic.static]]. `dynamic_legacy`, `legacy_never_switches`: [[ref:component.dynamic.legacy]].
- `flush_runs`, `rerun`, `output_current`: what a completed flush does to block effects that also read plain variables. `dynamic_follows`, `dynamic_reevaluates`, `dynamic_binding`: [[ref:component.dynamic.reactive]]. `build_scope`, `static_component`, `Frag.static_at_instantiation`, `Frag.static_reached` and `Frag.fragment_dynamic`: [[ref:component.name.evaluation]], also for elements in blocks that are rendered later or again. `Frag.static_kept`: a static element does not switch while the instance of its fragment is kept.
- `flush_completes`, `Frag.render_completes`, `expr_allOk`: the flushes complete when no expression can throw, as for names without a dot.

**Simplifications.**

- The elements of a fragment are fixed: each blocks keep their length while the program runs (the subcommand rejects an input in which one does not), and await blocks have a value that is no promise. Each fragment instance has its own machine, in which all block effects are top-level effects, and the conditions and keys of the blocks around it are evaluated in every flush. Outros, props and `bind:this` are not modelled here.
- The abstract syntax does not contain the declarators of a declaration tag, so whether one uses a rune is an answer of the JavaScript oracle (`dr`).
- The theorems about dynamic elements are about flushes that complete. An evaluation that throws in a flush ends the run of the model.
- A static element whose component is undefined or null is implementation-defined (Annex E); the model keeps the value.

## Event attributes of elements {#sec-annex-d-lean-pkg-12-events-03}

The modules `SvelteRender/Pkg12Events03*.lean` (package 12-events-03) model the elements of a page with their attributes: which listeners and delegated handlers their event attributes and spread attributes give, and what is set on them. The page and the dispatch are those of [[ref:sec-annex-d-lean-pkg-12-events-02]], and ApplySpreadAttributes is `Unify.Spread.step6`. `svelte-model event-elements` runs the definitions below; `tools/lean-packages/12-events-03.js` generates `90-formal-pkg-12-events-03` from it.

**Definitions.**

- `Decl` is an element of a template: its name, namespace and property setters (`Kind`), whether it is a `svelte:element`, and its attributes (`Item`): text attributes, attributes with an expression value, and spread attributes. `Item.event` is IsEventAttribute ([[ref:sec-iseventattribute]]). `Decl.merges` tells whether the attributes are applied together as one merged object ([[ref:sec-event-spread]]).
- `Dom` is what the runtime sets on an element: content attributes, properties, and the trace of all operations. `Item.apply` is ApplyAttribute ([[ref:sec-applyattribute]]) and `Dom.applySpread` is ApplySpreadAttributes ([[ref:sec-applyspreadattributes]]).
- `ES` is a page with its elements and the values of the expressions. `estep` performs one operation: one of the tree, of the delegation roots or of user code, the creation of an element, a new value of an expression, or an update, which applies the merged object, or the attributes that are not event attributes, with the current values (`Item.update`). `EReach S` says that operations produce `S`. `ES.run` is a dispatch. `ES.callsOf` are the calls that come from one attribute or key.
- `delegates name`: the type of the name is a delegated event type and there is no `capture` suffix. `ES.Reaches`: the phase of the event includes the node. `ES.Delegates`: the event bubbles, its path contains the element, the element is in the mount target `r` of a component other than the document, and it is the target or not disabled. `ES.OnlyCalls`: what every call that comes from one attribute or key is. `ES.StoppedAt`: a handler that is called before the listener of the element stopped propagation, or a delegated handler that a listener of the same element ran threw. `ES.StoppedUpTo`: propagation was stopped in the capture phase, by a delegated handler nearer to the target, or by a listener of the path up to `r`.

**Theorems.** They hold for every page that satisfies `EReach`, every event, and whatever the handlers do.

- `target_plain`, `target_capture`, `target_pointer`, `target_empty`: EventAttributeTarget for every name.
- `attribute_called` ([[ref:event.attr.type]], [[ref:event.attr.capture]], [[ref:event.attach.delegated]], [[ref:event.attach.direct]]): the handler of an event attribute is called only by an event of its type, and only by the listener or the delegation that its name requires, whatever the event; and such an event calls it once by a managed listener on the element, in the phase of the name, or once by event delegation; or the event was stopped before. `attribute_capture`, `pointer_capture` ([[ref:event.attr.pointer-capture]]), `empty_type` ([[ref:event.attr.empty-type]]) and `custom_event` ([[ref:event.attach.custom-event]]) are its cases.
- `phases`: the calls of the capture phase precede all others. `special_called`: the types and the phases for `svelte:window`, `svelte:document` and `svelte:body`.
- `key_called` ([[ref:event.spread.handler]], [[ref:event.spread.delegated]]): the same for the current value of a key of a merged object, which `key_value` gives. `key_sets_nothing`: a key that starts with `on` causes its event handler and no other operation, and a longer key that starts with `On`, `ON` or `oN` causes none.
- `other_case`, `two_key` ([[ref:event.spread.other-case]]): a key that does not start with exactly `on` is no event handler; the keys `On`, `ON` and `oN` are set as attributes, and by `touches_two` no key but these three changes that attribute.
- `event_sets_nothing`, `kind_page` ([[ref:event.custom-element]]): an event attribute sets nothing on its element, at creation and at updates, and the listeners of an element do not depend on its name or its property setters.
- `Pkg12Events03Examples.lean`: the hypotheses are satisfiable.

**Simplifications.** The values of attributes are undefined, null, Booleans, Strings and functions. The operations for `class`, `style` and `autofocus` are recorded and not performed, and the `value` of `select` and `textarea` is outside the model. A property that is assigned does not change a content attribute in the model. The order in which ordinary attributes and event attributes of one element are applied is not modelled, because neither reads what the other changes. The object of a spread attribute has fixed keys; a key that is removed has the value null. The delay of the touch, pointer and wheel listeners is not modelled.

## Handler functions of event attributes {#sec-annex-d-lean-pkg-12-events-04}

The modules `SvelteRender/Pkg12Events04*.lean` (package 12-events-04) evaluate handler expressions: when an expression is evaluated, with which this value and which active reaction, and what a handler function does with the value. `svelte-model event-handlers` runs the definitions below; `tools/lean-packages/12-events-04.js` generates `90-formal-pkg-12-events-04` from it.

**Definitions.**

- `Ex` is a small language of expressions: literals, function expressions and arrow functions, state, deriveds, variables that are not signals (imported bindings), `this`, `$effect.tracking()`, calls, tagged templates, spread elements, `new`, assignments, updates, sequences, conditionals, `throw`, and a dispatch of an event. `Pr` is a program with its mode (`dev`) and the choice of the implementation to memoize (`memo`, [[ref:sec-annex-e-events]]).
- `go` evaluates tasks: expressions, calls, Get ([[ref:sec-get]]), UpdateDerived ([[ref:sec-updatederived]]), IsDirty ([[ref:sec-isdirty]]), ExecuteDerived ([[ref:sec-executederived]]), a handler function (`.hnd`), a dispatch (`.disp`). A step consumes fuel; `Runs` is a run that did not run out of fuel, and does not depend on the amount (`Runs.det`).
- `mkHandler` is CreateHandlerFunction ([[ref:sec-createhandlerfunction]]): a function (`HFn.value`), the expression (`reread`), or a memo (`memo`). `finishH` is its steps 5.b to 5.e. `El.applySpread` is ApplySpreadAttributes with ApplySpreadEventHandler ([[ref:sec-applyspreadeventhandler]]).
- `step` performs one operation: the creation of an element, an effect or a template expression, code outside any reaction, `addEventListener`, a flush. `Reach P s`: operations lead to `s`. `Moves P s s'`: parts of operations lead from `s` to `s'`, so that a theorem about it holds also in the middle of a flush or of an evaluation.
- `Made` is the creation of an element without spread attributes that has an event attribute, `MadeM` that of an element with a merged object. `CalledAt`: a dispatch calls one listener once, in the state `s0`. `Handled` adds the result `q` of the evaluation of the handler expression.
- `CurrentValue`, `Evaluates`: a value is the result of an evaluation of an expression, performed in this run (`Past`), whose recorded reads are all up to date and have the values that the signals have now. `SelfRead`: the evaluation threw `derived_references_self`, because it read a derived whose evaluation had dispatched the event. `St.ch` counts the writes that changed a source and the reads of this kind.

**Theorems.** They hold for every program, in both modes and for both choices of memoization.

- `handler_function` ([[ref:event.handler.function]]), `handler_arrow_lexical`, `handler_nested_arrow` (a function that any other handler expression creates and gives as its value, `Ex.made`) and `svelte_element_arrow` ([[ref:event.handler.arrow-lexical]]).
- `handler_reevaluated`, `reevaluated_state`, `reevaluated_derived`, `assigned_state` ([[ref:event.handler.reevaluated]]); `handler_imports`, `assigned_import` ([[ref:event.handler.imports]]).
- `memoized_not_at_creation`, `memoized_first_dispatch`, `memoized_current` ([[ref:event.handler.memoized]]). They follow from `go_un` (a memo is touched only by its handler function) and `go_spec` (without a write, a derived that is up to date is not evaluated again, and after Get it is up to date), and `go_some` (an evaluation that completes normally made no read of a derived that was being evaluated).
- `handler_nullish` ([[ref:event.handler.nullish]]), `handler_not_callable` ([[ref:event.handler.not-callable]]), `handler_dev_warning`, `production_no_warning` ([[ref:event.handler.dev-warning]]).
- `handler_untracked`, `dispatch_untracked`, `handler_context` ([[ref:event.handler.untracked]]): without any hypothesis on the state.
- `spread_not_callable`, `spread_called`, `spread_nullish`, `spread_calls` ([[ref:event.spread.not-callable]]); `spread_evaluated_at_creation`, `spread_evaluated_after_flush`, `spread_not_by_dispatch` ([[ref:event.spread.evaluation]]); `svelte_element_merges`, `svelte_element_handlers`, `svelte_element_on`, `svelte_element_evaluation` ([[ref:event.svelte-element]]).

**Simplifications.**

- `memoized_current`, `reevaluated_derived`: the value is current unless the evaluation itself, through a dispatch in it, changed state (`Examples.memoStale`) or read a derived that was being evaluated, and unless the event is dispatched by the evaluation of the same memo or derived. A memo that threw `derived_references_self` keeps the exception while the version of the derived is the recorded one (`SelfRead`, `Examples.selfKept`), as [[ref:reactivity.derived.error-value]] says. This is the exception that [[ref:event.handler.memoized]] makes; what the handler function does then is implementation-defined, and no generated test depends on it.
- `spread_evaluated_after_flush` is about flushes that completed, about effects whose last run completed normally, and about flushes in which no derived was read while it was evaluated.
- Propagation is not stopped, all event types bubble, and elements are not removed; the event path, `stopPropagation` and the arguments of a handler are those of [[ref:sec-annex-d-lean-pkg-12-events-02]]. A listener receives no event argument.
- A read of a derived during the check of its own dependencies is an error, like a read during its evaluation. A flush runs the render effects, then the user effects, in the order of their creation, in rounds, without batches or teardown functions, and ends at the first exception.
- Stores, props and legacy variables are not separate expressions: they are state or deriveds here, and the tests `reevaluated-store`, `-prop`, `-legacy` and `-await` write the state of the model in these forms. Values are primitives, functions, elements and opaque objects; Strings are not converted to numbers.

## Calls of transition functions {#sec-annex-d-render-transition-calls}

`Pkg13Transitions03*.lean` of SvelteRender (package 13-transitions-03) state when and how a transition function is called ([[ref:sec-transition-functions]], [[ref:sec-gettransitionconfiguration]]) for the machine that the subcommand `transition-calls` runs.

**Definitions.** `St` extends the transition machine `UState` of `MotionUnits.lean`. It keeps its functions for runs, for the instantiation and the destruction of content, for failed boundaries and for the clock, and replaces what happens between the request of a transition and the start of its run: parameters expressions (`PExp`) over state variables, deriveds of the root component (evaluated by the reactivity machine `SvelteReactivity.XM`) and deriveds of the content; the second argument (`Arg`), with the new objects and their own properties (`St.objs`), which a transition function may extend (`Ctx.writes`); configurations with optional properties (`Raw`, `Config.ofRaw`); intros as effects after the insertion; and deferred configurations as tasks of a queue that the flush drains. The history `hist` records the writes, insertions, removals, requests, calls, runs, calls of deferred configurations and ends of intros. `Reach` are the states after `mount` and any flushes and animation frames. `Valid` says when each event may follow a history (`Ok`) and what must follow it (`Next`); `denP` is the meaning of a parameters expression.

**Theorems.**

- `reach_rest`, `reach_valid`: the invariant of the machine, and that the history of every reachable state is `Valid`; the following are consequences.
- `name_lazy`, `name_reassigned`: [[ref:transition.name.lazy]]. `params_value`: the value of the parameters expression at every request ([[ref:transition.params.lazy]]), where `locVal` is the current value of a derived of the element's component or, for an outro, its last value; `params_lazy` and `params_lazy_root`: it is the meaning of the expression, except for a derived of the content being removed whose value has changed since a transition of the element read it ([[ref:derived.inert.paused]]).
- `ofRaw_default`, `ofRaw_given`, `run_plays`, `start_default`, `default_finishes`, `default_finishes_deferred`: [[ref:transition.config.defaults]].
- `fn_arguments`, `dirOf_iff`: [[ref:transition.fn.arguments]]. `params_default`, `params_absent`: [[ref:transition.fn.params-default]].
- `fn_timing`, `fn_same_flush`, `fn_not_called`: [[ref:transition.fn.timing]].
- `fn_reuse`, `fn_reuse_all`: [[ref:transition.fn.reuse]]. `fn_fresh`: [[ref:transition.fn.fresh]]. `finishRun_introEnd` and `startRun_introEnd` link the history to FinishRun and StartRun.
- `fn_deferred`, `deferred_each_run`, `deferred_reversed`: [[ref:transition.fn.deferred]], [[ref:transition.fn.deferred-each-run]]; the deferred configuration is not called for a run that was aborted before its microtask (step 2.b of [[ref:sec-runtransition]]).

`Pkg13Transitions03Examples.lean` satisfies the hypotheses with a run of `{#if v0}<p transition:v1={v2 + d}>{/if}` that is removed, reversed and removed again.

**Simplifications.** `<svelte:element>` keeps its tag, content whose rendering is delayed (`later`) is not shown, and `animate:` directives do not play. The initial styles of an intro are applied when the run is created. A derived of the content is evaluated at every read that is not inert. A deferred configuration does not return another function. The number of arguments, and that the argument of a deferred configuration has no property besides `direction`, are checked by the generated tests only. A configuration that is `undefined` or `null` is kept as [[ref:sec-gettransitionconfiguration]] says; the reference calls the function again when an outro with such a configuration has finished and the content, which waits for other outros, is selected again. The order of the calls of different transitions in one flush is implementation-defined, and the tests do not compare it.

## Context, exceptions and events of transitions {#sec-annex-d-render-transition-context}

`Pkg13Transitions04*.lean` of SvelteRender (package 13-transitions-04) state in which context the code of a transition directive and the handlers of transition events run, what they read, and where their exceptions go ([[ref:sec-gettransitionconfiguration]], [[ref:sec-transition-events]]), for the machine that the subcommand `transition-context` runs.

**Definitions.** `Tmpl` has elements (with `bind:this`, transition directives, event attributes and listeners added by an attachment), `#if`, `#key`, keyed `#each` and `<svelte:element>` blocks, boundaries that can or cannot handle errors, components with `$effect`s, and expression tags. User code (`Code`) reads signals and `bind:this` variables, and calls `$effect.tracking()` and `$effect` (which throws without an active effect); the function reference, the parameters expression and the function of a directive (`Part`) may also throw. `St` has the active reaction, the active effect, the dependencies, the effects that have to run, and the instantiated content; `inst`, `upd`, `runQ` and `step` are the instantiation, the traversal of a flush, its user effects and an operation. The dispatch of an event is `Pkg12Events01.dispatch` on the listeners along the path of the element. The history `hist` records every action of user code with its context, every GetTransitionConfiguration with who requested it (the target of an intro, or a block), exception, handling, assignment of `bind:this`, listener and dispatch. `Reach` are the states after `mount` and any flushes, ends of animations and `addEventListener` calls. `Le` is what every step keeps and adds, `G` the order of the history, `WT` the agreement of the records with the content, and `QB` and `QOK` the order of the user effects.

**Theorems.**

- `Reach.inv`: the invariant of the machine; the following are consequences.
- `bind_this_first`, `bind_this_read`: [[ref:transition.params.bind-this]], for every evaluation, not only that of the first intro.
- `directive_untracked`, `getConfig_quiet`, `dependencies`, `flush_runs`: [[ref:transition.fn.untracked]]. The last one says that only an effect that has itself read a changed signal runs again.
- `getConfig_throws`, `error_boundary`, `error_new_content`, `error_outro_construct`, `content_boundaries`: [[ref:transition.fn.error]]. An exception is raised exactly when an evaluation throws; for an element that the flush creates it goes to the nearest boundary around the element, and for an outro to the nearest one around the block whose update removes the content. `flush_requests` gives, for every GetTransitionConfiguration of a flush, the target or the block that requested it (`Requests`).
- `transition_events`, `handlers_untracked`, `dispatchEv_hist`, `startRun_event`, `finishRun_event`: [[ref:transition.events]].
- `event_attributes`, `event_listeners`, `event_calls`, `attrLis_transition`: [[ref:transition.events.handlers]]. `callsOf_eq` is the closed form of the dispatch of an event that does not bubble: the capture listeners of the path from the outermost node, then the other listeners of the target.

`Pkg13Transitions04Examples.lean` satisfies the hypotheses with runs of an `#if` block in a boundary whose element has `bind:this`, a transition that throws while a variable is truthy, an event attribute and an attachment.

**Simplifications.** Time is abstract: the end of an animation is an operation, and there is no progress and no `tick`, so a run that is reversed before its first frame does not end at once as it does in the implementation; the tests let animations end. Deferred configurations, `inert`, `{:else}` and `{#await}` are not in the model. The items of an each block are removed one by one, not as a group. User code does not write state, handlers do not stop the event, and event attributes of delegated types are left out. A derived is a value computed from state variables. `bind:this` variables are not reactive (see [[ref:sec-annex-f-bind-this-outro]]). A boundary that has failed is not reset. The flush is in sync mode ([[ref:sec-annex-f-outro-error]] is about async mode and writes of effects).

## `class:` directives on the client {#sec-annex-d-render-class-directives}

`Pkg14ElementDirectives03.lean`, `...Tree.lean`, `...Reqs.lean`, `...Tiny.lean`, `...Command.lean` and `...Examples.lean` (package 14-element-directives-03) model how the class of an element is written when it is created and changed by updates, and state the requirements of [[ref:sec-class-directive-runtime]].

**Definitions.** `tokenSet base hash dirs` is ClassTokenSet with the scoping class. `setClass` writes the class of an element: the whole attribute when the class value changed, and otherwise only the directives whose value changed. `startTag` evaluates a start tag to the base and the directive values, from the `class` attribute or from the merged object of ApplySpreadAttributes (`Unify.Spread.apply`). `elStep` is one run of the effects of an element, `stepL` mounts or updates a fragment, and `run` mounts a template (`TNode`) in one scope and updates it in others. `hostsL` lists the elements of an instance and `Host.classList` their classes. `IsBase` says what the base is: the class String of the attribute, converted with ToClassValue except for a quoted value, a literal, a template literal and a binary expression on an element without spread attributes; `TagOK` is what the early errors and the grammar guarantee for a start tag.

**Theorems.**

- `class_set`, `class_truthy`, `class_precedence`, `class_position`, `class_update`: [[ref:class.set]], [[ref:class.truthy]], [[ref:class.precedence]], [[ref:class.update]], after any sequence of updates.
- `class_no_attribute`, `class_no_attribute_created`: [[ref:class.no-attribute]], for a base without white space, for the elements of a mount and for those that an update creates.
- `lowered_ok`: every start tag is in the model; `on:`, `let:` and the bindings of properties other than `value` and `checked` do not change the class and are left out.
- `class_spread`: [[ref:class.spread]].
- `class_svg`: [[ref:class.svg]].
- `class_svelte_element`, `class_svelte_element_run`, `class_svelte_element_none`, `class_svelte_element_render`: [[ref:class.svelte-element]]; the last relates `elStep` to the classes that `render` computes.
- `verbatim_name`, `class_name_verbatim`: [[ref:class.name.verbatim]], from a match of `ClassDirective` in any source text.
- `class_shorthand`, `class_shorthand_reads`, `class_shorthand_store`, `class_shorthand_lowered`, `class_shorthand_rules`, `class_shorthand_reference`: [[ref:class.shorthand]].
- `class_modifiers`, `class_modifiers_lowered`, `class_modifiers_rules`: [[ref:class.modifiers]].
- `distinct_names`: when `check` does not report `attribute_duplicate`, the class names of an element are different.
- `tinyLaws`, `tinyText`, `tinyIdent`: the laws `ClassLaws`, `TextLaw` and `IdentLaw` hold for the oracle of the subcommand.

**Simplifications.** A template consists of regular elements and `<svelte:element>`; blocks and components only choose the scope and are not in it. A step evaluates every start tag again, so how often a condition is evaluated is not modelled (it is implementation-defined). Class values are compared as Strings, one of the allowed behaviors for an object that is changed in place. The model does not predict the `class` attribute of an element without `class:` directives. The class of an SVG element is written through the attribute and that of an HTML element through the property, which the model takes as the same effect. The hydration of an existing class is not in the model; the generated tests run it. `IdentLaw` is stated for a set of identifiers, which for the subcommand are the ASCII identifiers of the tiny language.

**Subcommand.** `class-directives` takes a component, the values of its variables and stores in each step, and the element names of its style rules, and returns the elements with their classes after each step (`run`). It rejects a start tag that is not `TagOK`. `tools/lean-packages/14-element-directives-03.js` generates `tests/suite/90-formal-pkg-14-element-directives-03` from it.

## `style:` directives on the client {#sec-annex-d-render-style-directives}

`Pkg14ElementDirectives04.lean`, `...Tree.lean`, `...Reqs.lean`, `...Tiny.lean`, `...Command.lean` and `...Examples.lean` (package 14-element-directives-04) model how the inline style of an element is written when it is created and changed by updates, and state the requirements of [[ref:sec-style-directive-runtime]].

**Definitions.** `Css` is what the model takes from CSS: the tokenizer, the names of the properties and the values that they accept. `declarations css base dirs` is StyleDeclarations, on the declarations that `Integ.declsOf` reads (`declarations_styleDecls` relates it to `Integ.styleDecls`). `blockOf` parses a List of declarations as a declaration block, with one declaration for each name. `setStyle` writes the inline style of an element: as a whole when the base changed, and otherwise only the properties of the directives whose value changed. `startTag` evaluates a start tag to the base and the directive triples, from the `style` attribute or from the merged object of ApplySpreadAttributes (`Unify.Spread.apply`). `elStep` is one run of the effects of an element, `stepL` mounts or updates a fragment, and `run` mounts a template (`TNode`) in one scope and updates it in others. `Host.get` is the value and the priority of a property. `IsBase` says what the base is. `absent` is the definition of [[ref:sec-style-directive-runtime]]: an object that is converted to the empty String is not absent, so it gives a custom property the empty value.

**Theorems.**

- `style_set`, `style_absent`, `style_important`: [[ref:style.set]], [[ref:style.absent]], [[ref:style.important]], after any sequence of updates.
- `style_text_value`, `style_expression_value`, `style_text_rules`: [[ref:style.text-value]].
- `style_custom_property`, `name_noWs`: [[ref:style.custom-property]]; the second is about a match of `StyleDirective` in any source text.
- `style_name_case`, `style_name_lower`: [[ref:style.name.case]].
- `style_precedence`, `style_position`, `style_order`: [[ref:style.precedence]].
- `style_update`, `setStyle_good`: [[ref:style.update]].
- `style_no_attribute`: [[ref:style.no-attribute]].
- `style_spread`: [[ref:style.spread]].
- `style_svelte_element`, `style_svelte_element_run`, `style_svelte_element_none`: [[ref:style.svelte-element]]. `style_render` relates `elStep` to the declarations that `render` computes, for a base that `parseDecls` reads as the CSS tokenizer does, and values that are not objects with an empty String (`renderValue_eq`).
- `style_shorthand`, `style_shorthand_step`, `style_shorthand_reads`, `style_shorthand_store`, `style_shorthand_rules`, `style_shorthand_reference`: [[ref:style.shorthand]].
- `distinct_css_names`: the CSS names of the directives of an element are different when `check` does not report `attribute_duplicate` and no two names differ only in case.
- `tinyLaws`, `tinyString`, `tinyText`, `tinyIdent`: the laws `StyleLaws`, `StringLaw`, `TextLaw` and `IdentLaw` hold for the oracle of the subcommand.

**Simplifications.** A template consists of regular elements and `<svelte:element>`; blocks and components only choose the scope and are not in it. A step evaluates every start tag again, so how often a value is evaluated is not modelled (it is implementation-defined). Values are compared as Strings, so an object whose String changes in place is a changed value (implementation-defined). The start tags are those that `lowerAttrs` supports: a run with an `on:` or `let:` directive or a binding other than `bind:value` and `bind:checked` ends with an error of the model. A step in which a directive value is not valid for its property ends with an error of the model ([[ref:sec-style-directive-invalid]]). Every property is independent of the others: that a shorthand property such as `border` sets and removes other properties is not modelled; on update, overlapping properties are implementation-defined ([[ref:sec-style-directive-overlap]]). The value of a property is the String that was set, without the serialization of CSSOM. The base of a falsy value that is not nullish is its String, which has no declarations. The hydration of an existing style is not in the model; the generated tests run it.

**Subcommand.** `style-directives` takes a component and the values of its variables and stores in each step, and returns the elements with the declarations of their inline styles after each step (`run`). It rejects a start tag with two directives of the same CSS name. `tools/lean-packages/14-element-directives-04.js` generates `tests/suite/90-formal-pkg-14-element-directives-04` from it.

## Configurations of the transition functions {#sec-annex-d-render-pkg-21-stdlib-motion-03}

`SvelteRender/Pkg21StdlibMotion03*.lean` evaluate the source of [[ref:sec-svelte-transition]] in the reference implementation, `src/transition/index.js`, and prove the common rules of [[ref:sec-transition-common]], SplitCssUnit, and the configurations and declarations of `fade`, `blur`, `fly` and `scale`.

### Definitions {#sec-annex-d-render-pkg-21-stdlib-motion-03-defs}

- `Ex`, `Bl` and `Fn` are the expressions, bodies and functions with a destructured parameter that the file uses. `Ex.eval` and `exec` evaluate them, with the Numbers of [[ref:sec-annex-d-stdlib-pkg-easing]].
- `World` is what the host answers at one moment: computed styles, rectangles and path lengths. The value of `getComputedStyle` is a live declaration (`Val.decl`), which is read in the world of the time of the read. `Js` has the operations that the theorems leave open: `Math` and `**`, StringToNumber, Number::toString, `parseInt`, and the functions and objects of the user.
- `fadeFn`, `blurFn`, `flyFn`, `slideFn`, `scaleFn`, `drawFn` and `crossfadeFn` (the inner function that makes the configuration of a counterpart) are the functions of the file as data, and `ownFns` the functions used as defaults. `tools/lean-packages/21-stdlib-motion-03.js` parses the file and fails if a term is not the parsed one.
- `transition J W f n a` is the call of the function `f`: a `Config`, the list of the properties of the returned object, in which `css` is a closure. `cssText J W' c args` is a later call of `css` in the world `W'`.
- `splitCssUnit` is SplitCssUnit: `matchAll` is the match of the regular expression with greedy quantifiers and backtracking, `parseFloat` the function of ECMA-262.
- `specDefaults`, `fadeDecls`, `blurDecls`, `flyDecls` and `scaleDecls` are the defaults and the declarations of the clause. `Spells J l s` says that the text `s` is a CSS text of the declarations `l`, with the freedom of [[ref:sec-stdlib-motion-conventions]].

### Theorems {#sec-annex-d-render-pkg-21-stdlib-motion-03-theorems}

- `params_default` and `params_default_crossfade`: [[ref:lib.transition.params-default]]. `undefined` is an empty object, a parameter `undefined` gives the call with the default, and the result depends only on the values after the defaults.
- `config_shape`: [[ref:lib.transition.config-shape]], for the six functions and every argument other than `null`.
- `computed_at_call` and `computed_at_call_crossfade`: [[ref:lib.transition.computed-at-call]]. The proof is that no `css` contains a read of the host (`Bl.still`). `late_read` shows a function that violates the statement. `crossfade_returns`: the configuration of a counterpart and the texts of its `css` exist for all parameters.
- `split_unit` and `css_unit`: [[ref:lib.transition.css-unit]], for every numeral, unit and surrounding white space, and for `fly` with one of `x` and `y` or both.
- `fade_config`, `blur_config`, `fly_config`, `scale_config`: [[ref:lib.transition.fade.config]], [[ref:lib.transition.blur.config]], [[ref:lib.transition.fly.config]] and [[ref:lib.transition.scale.config]]. The easing defaults return the results of the tables of [[ref:sec-svelte-easing]] for every Number.
- `fade_css`, `blur_css`, `fly_css`, `scale_css`: [[ref:lib.transition.fade.css]], [[ref:lib.transition.blur.css]], [[ref:lib.transition.fly.css]] and [[ref:lib.transition.scale.css]], for all styles, parameters and Numbers *t* and *u*. The numbers are those of the formulas of the clause without a tolerance.
- `spells_text`: two texts of the same declarations differ only in white space and a final `;`.

### The command `transition-config` and generated tests {#sec-annex-d-render-pkg-21-stdlib-motion-03-tests}

`svelte-model transition-config` runs `transition`, `crossfadeConfiguration` and `cssText` with a computable instance of `Js`. The generator compares them with the real module in Node.js on 700 pseudorandom calls, property by property and character by character, and writes `tests/suite/90-formal-pkg-21-stdlib-motion-03`: `defaults-*`, `css-*`, `unit-*` and `computed-at-call`.

### Simplifications {#sec-annex-d-render-pkg-21-stdlib-motion-03-simplifications}

- Get on the parameters object has no side effects and does not throw. Conversions of the user's objects to Numbers and Strings do not throw.
- The helpers `split_css_unit`, `css_dimension` and `assign` are definitions of the model; the generator compares their source text with a fixed text. The runtime warning of `slide` is a statement without effect.
- The maps of `crossfade`, its fallback and the deferred configurations are not part of this model.
- Computed values are taken from the host. That `getComputedStyle` returns the values of CSSOM is not modelled.
- The computable instance does not cover literals with a radix prefix in StringToNumber and `parseInt`.

## Content, snippet props, place and recursion of components {#sec-annex-d-render-pkg-15-components-05}

The modules `SvelteRender/Pkg15Components05*.lean` (package 15-components-05) state which props the snippet blocks and the content of a component element give, what the child renders for them, where the DOM of an instance is, and when recursive components have a result. The subcommand `component-content` runs the definitions: `progOf`, `mount`, `update` and `contentNames`.

**Definitions.**

- `progOf` lowers the templates of a list of components with one snippet table. `At` is the relation "this node occurs in the template", with whether white space is preserved at its place. `CompProps` relates a component element to the props of its lowered node: attributes, direct snippet blocks (`group`), and the content.
- `Counts` is the condition of [[ref:component.props.children-absent]] and [[ref:component.props.children-preserve-whitespace]] in words of code points; `isContentN` and `passesContent` are what the lowering computes.
- `Instantiated` and `FromElement` relate a component node of a program, the scope in which it is instantiated and the scope of the template of the child to the element in the source.
- `Instantiates` relates a fragment in a scope to the component templates and snippet bodies that rendering it instantiates, given by the values of the tests, collections and props. `renderFrom` is `render` with an arbitrary result where its bound is exhausted.
- `contentNames` and `contentEntries` give the definitions of steps 4 and 5 of CreateComponentProps ([[ref:sec-createcomponentprops]]) to `createProps` of [[ref:sec-annex-d-lean-pkg-15-components-04]].

**Theorems.**

- `program_component`: every component node of a program, at any depth and in every snippet body, comes from a component element of a template, with the props of `CompProps`. It uses that a run of the lowering only appends snippets under new numbers (`keep_all`) and that the number of a snippet block finds its own body (`decls_lookup`).
- `snippetProp_iff`, `snippet_prop`, `child_snippet`: [[ref:component.props.snippets]]. `content_prop`, `child_content`, `content_rendered`, `content_times`, `updated_content`: [[ref:component.props.children]], for every number of render tags and after every update. `children_iff`, `child_absent`: [[ref:component.props.children-absent]]. `content_prop` and `child_content` with preserved white space: [[ref:component.props.children-preserve-whitespace]]. `attribute_prop`, `child_attribute`: [[ref:component.props.children-attribute]].
- `child_text_preserved`, `child_absent_default`: the two white space cases in words of the option and the template: with the option a text node at any depth makes the content the prop `children`; without it, and outside of `pre` and `textarea` elements (`BelowPre`), content of children white space, comments and other snippet blocks gives none.
- `lowered_names`, `content_wins`, `snippet_wins`, `children_only_from`, `children_undefined`: the same for start tags with spread attributes and bindings, on the layers of the props object.
- `in_place`, `mount_in_place`, `update_in_place`, `lowered_in_place`: [[ref:component.instance.in-place]]. `cleanN_mark`: white space processing keeps every node and every code point that is not white space, in order, so what is before a component element in the template is before its instance.
- `recursion_terminates`, `recursion_measure`, `recursion_mount`: [[ref:component.recursive]] for every program. `tree_render`, `tree_acc`, `tiny_tree`: a component that instantiates itself for each child of a tree renders every tree; `tree_lowered`: its program is what the lowering gives for a template that names its own component. `loop_never`, `loop_not_acc`: a component that instantiates itself without a condition has no result.

**Simplifications.**

- The lowering rejects spread attributes, directives and custom properties on a component element, and `slot` attributes in its content (Annex B). The theorems for spread attributes and bindings are on the model of the props object, which shares `contentNames` with the lowering but is not run by `render`.
- The compile option `preserveComments` is not read: the theorems are for `false`, its default. With `true` a comment is content ([[ref:component.props.children-absent]]).
- White space of the content is also preserved below `pre` and `textarea` elements, as [[ref:component.props.children-preserve-whitespace]] says (test `preserve-pre`).
- Dynamic component elements and `svelte:component` are not in the lowering, so the theorems on the place of an instance say nothing about them. That nested component elements are not lost is stated for each lowered fragment (`lowered_in_place`), not for the whole program at once.
- `child_snippet` assumes that the names of the snippet blocks of an element are distinct and are not names of attributes, which [[ref:snippet.duplicate]] and [[ref:snippet.props.shadowing]] require.
- `update_in_place` is about instances in which no boundary shows its `failed` snippet. `updated_content` is about a child whose template is only render tags; next to other nodes, `in_place` and `content_rendered` apply.
- A component that recurs without an end is a model error at every bound; the error of the host is not modelled.

## Listeners and directives of the special elements {#sec-annex-d-lean-pkg-16-special-elements-04}

The modules `SvelteRender/Pkg16SpecialElements04*.lean` (package 16-special-elements-04) model component instances that contain `svelte:window`, `svelte:document` and `svelte:body`, from their instantiation to their destruction. The page and the dispatch are those of [[ref:sec-annex-d-lean-pkg-12-events-02]] and [[ref:sec-annex-d-lean-pkg-12-events-03]]. `svelte-model special-elements` runs the definitions below; `tools/lean-packages/16-special-elements-04.js` generates `90-formal-pkg-16-special-elements-04` from it.

**Definitions.**

- `Host` is one of the three elements and `Host.node` its target. `SpItem` is an item of its start tag: an event attribute, a `use:` directive, an attach tag, `bind:this`, or a `class:` or `style:` directive, whose value can be a call of user code.
- `World` is a page with variables, instances (`Inst`: listeners and effects) and the log of the calls of actions, attachments and cleanup functions. Each event attribute that is instantiated gets a cell, a number that identifies its listener function.
- `step` performs one operation: `mount` is InstantiateWindowElement ([[ref:sec-instantiatewindowelement]]) for the elements of a new instance; `flush` runs the effects (ApplyAction, ApplyAttachment, BindThis); `destroy` removes the listeners of an instance one by one and tears its effects down; `set` assigns a variable; `page` is any other operation on the page; `body` gives the document another body element. `Reach` says that operations produce a state.
- `World.fire` is a dispatch, `World.callsOf` the calls that one listener makes in it, `World.trace` the calls that one effect has made.

**Theorems.** They hold for an instance that is mounted in any state that satisfies `Reach`, whatever operations follow, and for every event.

- `attribute_called`, `calm_called`, `on_window`, `on_document`, `on_body` ([[ref:svelte-window.event]], [[ref:svelte-document.event]], [[ref:svelte-body.event]]): the listener of an event attribute calls the current value of its expression with the event, on the target itself, exactly once, unless an earlier handler stopped the event, and calls nothing else. `body_non_bubbling` ([[ref:svelte-body.event.non-bubbling]]) is the case of an event that does not bubble.
- `current_handler`, `nullish_ignored` ([[ref:svelte-window.event.current-handler]]). `window_capture_handler`, `window_capture_first` ([[ref:svelte-window.event.capture]]): the calls of the capture listeners of `window`, that of the handler among them, precede those of all other nodes.
- `listeners_exact`, `destroy_handlers`, `attribute_removed`, `special_calls` ([[ref:svelte-window.event.teardown]], [[ref:svelte-document.event.teardown]], [[ref:svelte-body.event.teardown]]): the listeners on each node are exactly those of the instances that are not destroyed.
- `action_applied`, `attachment_applied`, with `action_called`, `attachment_called` and `directive_cleaned` ([[ref:svelte-window.action]], [[ref:svelte-document.action]], [[ref:svelte-body.action]]): the calls with the target as their node, and their cleanup.
- `bind_this` ([[ref:svelte-document.bind-this]], [[ref:svelte-body.bind-this]]).
- `class_style_ignored`, `lowerTargetAttrs_ignores` ([[ref:svelte-window.class-directive-ignored]]): `class:` and `style:` directives change no run and not the lowering of `render`. `SvelteStatic/Pkg16SpecialElements04Accept.lean` proves that they are accepted (`class_style_items_ok`, `class_style_accepted`).
- `Pkg16SpecialElements04Examples.lean`: the hypotheses are satisfiable.

**Simplifications.** Values are undefined, null, Booleans, Strings, functions and nodes; `bind:this` binds a variable. The function that an action or attachment returns depends on the function and its arguments only. The `update` method of actions, the dependencies that an attachment reads while it is called, and the TypeError for a value that is not callable are not modelled. Bindings other than `bind:this`, legacy `on:` directives and server rendering are outside the model. The effects of all instances run in the order in which the instances were mounted. The delay of the touch and wheel listeners is not modelled: a test waits for a microtask before it dispatches.

## slide and draw {#sec-annex-d-render-pkg-21-stdlib-motion-04}

`SvelteRender/Pkg21StdlibMotion04*.lean` prove what [[ref:sec-transition-slide]] and [[ref:sec-transition-draw]] say, about the source of the reference implementation as [[ref:sec-annex-d-render-pkg-21-stdlib-motion-03]] evaluates it, and model the runtime warning of `slide`.

### Definitions {#sec-annex-d-render-pkg-21-stdlib-motion-04-defs}

- `slideDecls` and `drawDecls` are the declarations of the two clauses, `drawLength` is DrawLength. `idlName` is the name by which the source reads a computed value (`paddingTop` for `padding-top`).
- `StartsWithNumber s`: after white space and a sign, the text has a digit, a point and a digit, or `Infinity`.
- `ParsesInt J`: the function `parseInt` of the host does what ECMA-262 says about a text that starts with a decimal integer of at most 20 digits.
- `Rt` is the state outside of a call: the variable `slide_warning` of the module, the microtask queue, and the warnings emitted so far. `execD` is `exec` with the statement of the warning (`warnStmt`), and `transitionD` is a call in a state.
- A program is a list of steps `Ev`: a call in any world, a microtask that the program queues, or the run of the oldest microtask. What a microtask of the program does is the list of the steps after its `job`. `after` is the state after a program. A microtask checkpoint has completed when the queue is empty.
- `Warns W n`: the computed `display` of the node contains `contents`, `inline` or `table`. `Emits` and `Silent`: a step emits the warning once, or nothing.

### Theorems {#sec-annex-d-render-pkg-21-stdlib-motion-04-theorems}

- `slide_config`, `slide_css`, `slide_axis_x`: [[ref:lib.transition.slide.config]], [[ref:lib.transition.slide.css]] and [[ref:lib.transition.slide.axis-x]], for every parameters argument other than `null`, and for `css` called at any later time.
- `slide_unresolved`: [[ref:lib.transition.slide.unresolved]]; `parseFloat_nan`: ParseFloat gives NaN exactly for the texts that do not start with a number.
- `slide_warning`: [[ref:lib.transition.slide.warning]], in both modes; `emits_iff` is the exact condition for a step to emit the warning, and `transitionD_result` says that the statement does not change the configuration.
- `warning_microtask`, `warning_once`: [[ref:lib.transition.slide.warning-once]]. After a warning, no call emits until the microtask that the warning call queued has run, whatever other microtasks run before it; a call after it emits. Nothing is emitted between a warning and the next microtask; a call after a completed checkpoint emits again; a call for such a node is silent only if the queue has never been empty since an earlier warning.
- `draw_config`, `draw_duration`, `draw_css`: [[ref:lib.transition.draw.config]], [[ref:lib.transition.draw.duration]] and [[ref:lib.transition.draw.css]].
- `draw_length`: [[ref:lib.transition.draw.length]]; `integer_part`: the digits before the point are the quotient that the word integer part means.

### The command `slide-draw` and generated tests {#sec-annex-d-render-pkg-21-stdlib-motion-04-tests}

`svelte-model slide-draw` runs `transition`, `specDecls` and `cssText` on calls, and `runs` on programs. `tools/lean-packages/21-stdlib-motion-04.js` compares the declarations of the clause and the configurations with the real module in Node.js on 400 pseudorandom calls, and the text of `css` character for character, with a host whose answers change between the call and `css`; it compares the statement of the warning with the source, and writes `tests/suite/90-formal-pkg-21-stdlib-motion-04`.

### Simplifications {#sec-annex-d-render-pkg-21-stdlib-motion-04-simplifications}

- Those of [[ref:sec-annex-d-render-pkg-21-stdlib-motion-03]], except that the runtime warning has its effect here.
- A call of `slide` in a microtask that runs in the same checkpoint before the one that resets `slide_warning` emits nothing in the model, as [[ref:lib.transition.slide.warning-once]] says; the hand-written test `21-stdlib-motion/slide-warning-microtask` covers it.
- `parseInt` of a text that starts with `0x` is outside of `ParsesInt`; the computed value of a stroke width is never such a text.

## Component modules, instance exports and module evaluation {#sec-annex-d-render-pkg-01-source-text-05}

The modules `Pkg01SourceText05*.lean` model a program of component modules, Svelte modules and JavaScript modules on the machine of [[ref:sec-annex-d-lean]]. The subcommand `component-modules` runs it.

### Definitions {#sec-annex-d-render-pkg-01-source-text-05-defs}

- `Module` is the list of the top-level statements (`Item`) of a script and, for a component, its instance script and the expressions of its template. `record`, `resolve` and `exportedNames` are the export entries, ResolveExport and GetExportedNames of ECMA-262, and `nsBnd` and `nsKeys` the namespace object. `Exports` is the relation between a module, a name and a binding that the export declarations define.
- `Run.bnd` is what a name denotes in the scope of a module or of an instance, `instanceExports` is InstanceExports ([[ref:sec-instanceexports]]), and `cur` is the current value of a binding. Each variable of each module and of each instance has a source of its own (`cell_inj`).
- `World` is the state of a run with its trace: the start of each statement and each output. `evalModule` is the evaluation of a module by the host, `loadModule` adds the effects that the scripts create in effect roots ([[ref:sec-effect-root]]), `instantiate` the creation of an instance, `perform` one operation after the start (a statement of a script or an event handler, `mount`, `hydrate`, `render`, `flushSync()`, a dynamic import), and `runOps` a run. `Good` is the invariant, and `good_run` proves it for every state of every run.
- `Visit` is the order of InnerModuleEvaluation of ECMA-262, defined on the import declarations alone.
- `Mirror`: a value with a state proxy in the place of each object, at every depth.

### Theorems {#sec-annex-d-render-pkg-01-source-text-05-theorems}

- `module_script_once`, `module_dependencies_first`: every module to which the imports of the entry lead is evaluated once, its statements in order, after the modules that it requests, except those that lead back to it ([[ref:source.module-script.once]], [[ref:source.module.evaluation]]).
- `module_order`, `start_order`: the start and each dynamic import evaluate the statements of the scripts in the order of `Visit`, which is unique (`Visit.det`) ([[ref:source.module.evaluation]]).
- `module_effects`: an effect that the script of a module creates in an effect root outputs its value in the next flush, and again after a change of a signal that it reads ([[ref:source.module.evaluation]]).
- `module_bindings_shared`: all instances of a component share the variables of the module script ([[ref:source.module-script.once]]).
- `instance_script_once`, `instance_script_at_creation`: the instance script once for each instance, in order, before the output of its template ([[ref:source.instance-script.per-instance]]).
- `named_exports`, `no_named_exports`: the namespace object has exactly the names that the declarations of the script export with one binding, and `default` for a component; reads give the current value ([[ref:source.interface.named-exports]]). `via_depth` proves that the bound on chains of re-exports in `resolve` loses nothing.
- `default_is_component`, `default_same`, `mount_creates`, `mount_shows`, `render_creates`: [[ref:source.interface.default-export]].
- `module_exports_not_instance`: [[ref:source.interface.module-exports-not-instance]].
- `export_value`, `export_tracked`: a property reads the current value, and an effect that reads a state or derived through it runs again when the value changes ([[ref:source.interface.instance-export-value]]).
- `export_function`, `function_own_instance`, `export_const`: [[ref:source.interface.instance-export-functions]].
- `export_assign`, `export_assign_updates`: the assignment to a property is the assignment in the instance script, it also sets a state declared with `const`, and every effect shows the new state after the next flush ([[ref:source.interface.instance-export-assign-state]]).
- `export_module_binding`: [[ref:source.interface.instance-export-module-binding]].
- `module_state_single`, `module_state_shared`, `proxy_write`: one variable for every importer, and a write through one is shown by the effects of all ([[ref:source.module.state-sharing]]).

`Pkg01SourceText05Examples.lean` applies the theorems to a program with two instances of a component, a reader and an entry, and to modules with effects and a cycle.

### Generated tests {#sec-annex-d-render-pkg-01-source-text-05-tests}

`tools/lean-packages/01-source-text-05.js` reads the scripts of its cases with acorn, gives them to `component-modules`, and compares, after each operation, the log of the statements and outputs, the DOM of every instance, the names of the namespace objects and those of the instance exports objects. The test `defect-exported-import` shows a defect of the reference ([[ref:sec-annex-f-exported-import]]).

### Simplifications {#sec-annex-d-render-pkg-01-source-text-05-simplifications}

- Expressions are literals, names, property reads, `+` and `===`; numbers are integers. A function body has assignments and outputs and calls no function. No statement assigns to a function declaration; a reassigned one is a `let` variable that holds the function from the start (an example of `Pkg01SourceText05Examples.lean`). An `$effect` outputs one expression and writes nothing; it is a statement of the instance script or, in an effect root, of the script of a module, and no function creates one. The effects of modules are created after the evaluation of all modules of a start or an import, and the order of those of different modules is not modelled. No statement throws, and a read before the initialization gives undefined.
- The template is a list of texts. Child components with `bind:this` are `mount` operations of their parent, so the order of the outputs of a parent and its children is not modelled. `mount` performs `flushSync()`; `hydrate` differs from it only in the nodes, which are not modelled.
- Two different bindings of one name that `export *` reaches make the name ambiguous: `resolve` computes the bindings that all chains reach, and ends a cycle by a bound and not by the *resolveSet* of ECMA-262.
- The source of a property of a state proxy is created with the proxy. A write to a property that the proxy does not have is not modelled.
- The components of the instances that a run creates are fixed before the run.
- The function of a derived is one expression that reads deriveds declared before it. A value that a derived computes from a variable that is no signal is modelled only for constants.
- An assignment to a property of the instance exports object that is no exported state, or that is an imported one, does nothing in the model (implementation-defined).
- The theorems assume the early errors: no module and no instance script exports a name twice.

## Binding patterns and bindings to members of each items {#sec-annex-d-render-pkg-09-control-flow-06}

`SvelteRender/Pkg09ControlFlow06.lean` models the binding patterns of the contexts of each blocks and of the clauses of await blocks, and `bind:` directives with a member of an element. `Pkg09ControlFlow06Binding.lean`, `Pkg09ControlFlow06Parts.lean`, `Pkg09ControlFlow06Client.lean`, `Pkg09ControlFlow06Reqs.lean` and `Pkg09ControlFlow06Items.lean` prove the requirements. `Pkg09ControlFlow06Axioms.lean` audits every theorem; `Pkg09ControlFlow06Examples.lean` has build-time checks and examples that satisfy the hypotheses.

### Definitions {#sec-annex-d-render-pkg-09-control-flow-06-defs}

- `Prog`: a computation that asks questions about the state (`Q`: the element, a variable, a property of an object, an identifier that is not initialized). `out`, `asks` and `notes` give, for given answers, its result, the questions that it asks and the default values that it evaluates.
- `Pat`: binding patterns with nested patterns, computed keys, holes, default values and rest elements; `parsePat` reads them. `bindP` is BindingInitialization (ECMA-262 8.6.2).
- `codeOf` compiles a pattern to steps. `exec` and `serverBind` run the steps in order: the binding of `mount`, `update` and `render` (`ctxW`) and of the server. `slotC` and `bodyC` run a step when it is read and keep each default value in a cell, with the answers that it depends on: the binding on the client.
- `Late`: what an identifier gives before its initialization, a ReferenceError (server, development mode) or an implementation-defined value.
- `World`: the objects of the heap and the variables. `Block.flush` runs the items of an each block with their cells, and `Block.flushes` does so in one state after the other; `Block.setMember` is the set function of a `bind:` directive.

### Theorems {#sec-annex-d-render-pkg-09-control-flow-06-theorems}

- `server_bind_eq`, `parts`, `part_of`, `default_iff`, `restObj_get`, `restObj_order`, `dropV_get`, `dropV_length`, `each_scope`, `each_mount_update`, `each_render` ([[ref:each.context-pattern]]): each identifier has the part of the element at its path in the pattern. `client_reads`, `client_reads_part`: so it has when it is read lazily, whatever the cells hold from earlier states. `each_keyed_mount_update`, `each_keyed_render`: keyed blocks. `runItem_shows`, `flush_shows`: a run of a whole block shows these values, in development and in production mode.
- `block_default_once`, `flush_track`, `flushes_history`, `default_once`, `default_once_same`, `default_only_undefined`, `server_once` ([[ref:each.context-pattern.default-once]]): over any sequence of runs of a block the item of an element, which may move, evaluates a default value at most once as long as what it depends on does not change, and only for an undefined part.
- `tdz`, `tdz_property`, `tdz_direct`, `each_pattern_throws`, `client_tdz`, `dev_detects`, `dev_first`, `dev_tdz`, `flush_dev_tdz`, `flush_total` ([[ref:each.context-pattern.tdz]]): an evaluated default value that refers to a later identifier is a ReferenceError of the block; one that is not evaluated has no effect.
- `await_then`, `await_catch`, `await_then_switch`, `await_catch_switch` ([[ref:await.value-pattern]]): the clauses run in the scope with the parts of the then value or of the rejection reason, also when an update brings them.
- `bind_member`, `bind_context`, `bind_context_part`, `bind_index`, `write_frame`, `flush_items`, `bind_context_shows`, `bind_index_shows` ([[ref:each.bind-member]]): the set function writes this member of the element at the position of the item and nothing else, and the item shows the value.

### The command `patterns` and generated tests {#sec-annex-d-render-pkg-09-control-flow-06-tests}

`svelte-model patterns` runs a fragment with `mount`, `update` and `render`, and an each block with the cells of its items, and gives the DOM, the values that the items read and the default values that are evaluated. `tools/lean-packages/09-control-flow-06.js` writes `tests/suite/90-formal-pkg-09-control-flow-06` (40 tests); it fails if the lazy items and `mount` give different texts. All pass against the reference implementation. The header of the generator lists the cases that are left out because the reference departs from the specification.

### Simplifications {#sec-annex-d-render-pkg-09-control-flow-06-simplifications}

- Numbers are integers. Objects have data properties and no prototype. Iterators end and do not throw. An object that an expression creates has no identity and is not written to; an array is written only within its length.
- The operations `mount`, `update` and `render` bind the context without the index of the block, so a default value that refers to the index is modelled only by `Block` (test `each-default-index`).
- The evaluations of a default value by EachItemKey ([[ref:sec-eachitemkey]]) in a keyed block are not counted.
- A cell is valid while the answers that it was computed from are equal. In legacy mode the reference also evaluates a default value again after a mutation of the collection that changes none of them; the tests of legacy mode do not count evaluations.

## Bound elements: writes, content and hydration {#sec-annex-d-render-pkg-11-05}

`Pkg11Bindings05.lean` and `Pkg11Bindings05{Page,Command,Frame,Value,Hydrate,Content,Group,Textarea,Mount,Examples,Axioms}.lean`; command `bindings-page`; generator `tools/lean-packages/11-bindings-05.js`.

**Definitions.** `JsOps` are the operations on JavaScript values, with ToPrimitive computed from the methods of an object and the preferred type (`toPrimitive`, `textOf`). `Host` is what HTML decides: value sanitization, the fragment parser, `innerText`. An element `El` has its type, its content attributes, its children, and the states that HTML keeps apart from them: the value, the checkedness, the files, and the part of a date that is typed. `Inst` is an instance of the children: text, expression tags with the state in which they were created, elements with attributes, and blocks with their rendered branches; `Inst.update` updates it. `valueEffect`, `valueSetup`, `checkedSetup`, `filesEffect` and `contentEffect` are the steps of [[ref:sec-bindvalue]], [[ref:sec-bindchecked]], [[ref:sec-bindfiles]] and [[ref:sec-bindcontent]]. A `Page` has any number of elements over the variables of a component; `setups`, `flush`, `drain` (the microtasks of [[ref:sec-bind-hydration]]) and `tick` run it, `listener` is the event of a binding, and `run` a list of steps of the program and its user. `serverEl` is the element that the server output gives.

**Theorems.** All are for every page, and, except for those on single steps, about the state of the whole page after a mount, a hydration or a run.

- `value_property`: [[ref:bind.value.property]]. `number_event`, `number_any_event`: [[ref:bind.value.number]]. `setup_default`, `mount_nullish`: [[ref:bind.value.default-value]]. `checkbox_effect`, `checkbox_event`, `checkbox_flush`: [[ref:bind.value.checkbox]]. `date_run`: [[ref:bind.value.date-partial]].
- `textarea_as_text`: [[ref:bind.value.textarea]], as a simulation: a page with a `textarea` and the page with a text input in its place run in the same way. `mount_replaces`: a bound value that is not nullish stays and replaces the children; `hydrate_textarea`: a nullish one takes them, with [[ref:bind.hydrate.textarea-children]].
- `content_mount`, `content_change`: [[ref:bind.content.set]], with `textOf_default` for the order of `valueOf` and `toString`. `nullish_mount`, `nullish_change`: [[ref:bind.content.nullish]]. `children_static`: [[ref:bind.content.children-static]]; `update_keeps` says what one update may do, and `children_change` that an assignment makes one update to the new state.
- `sole_mount`: an element whose variable no other element binds has, after the mount or the hydration of the page, the state that its own setup gave it. With it `hydrate_value` and `hydrate_checked`: [[ref:bind.hydrate.user-input]]; `hydrate_files`: [[ref:bind.hydrate.files]].
- `hydrated_removes`, `strip_spec`, `strip_server`, `strip_server_checked`: [[ref:bind.hydrate.remove-defaults]].
- `hydrate_group`, `derived_checkbox`, `derived_radio`: [[ref:bind.hydrate.group]].

`Pkg11Bindings05Examples.lean` has pages that satisfy the hypotheses, with the values of the executable, whose laws are `Cmd.jsLaws` and `Cmd.hostLaws`.

**Simplifications.** The elements of a page are fixed: none is created or destroyed after the mount. The number of steps of a flush is limited, and an error ends it. An element has one binding and no attributes that change (the attributes of its children do). The theorems on one element suppose that no other element binds its variable; other elements are arbitrary. `textarea_as_text` supposes that no other element has the type of the input that takes the place of the `textarea`. A FileList and an array that a binding makes are values of the oracle; the executable gives all arrays that bindings create the same identity. The model of `innerText` in the tests is that of the DOM of the harness. The Numbers of the executable are integers; the theorems allow any values that satisfy the laws `JLaws`. The server elements of the model take the children of a `textarea` as static text. For radio buttons with a common `name`, `hydrate_group` supposes that the server rendered `checked` for the bound value; without it (for example with the bound value NaN) the effect of one member can uncheck another through the host. Focus and asynchronous batches are not modelled.

## Log of a transition run {#sec-annex-d-render-transition-log}

`Pkg13Transitions05*.lean` of SvelteRender (package 13-transitions-05) state when a transition run starts, with which arguments it calls `css` and `tick`, and in which order its events are ([[ref:sec-transition-run]], [[ref:sec-transition-events]]), for the machine that the subcommand `transition-log` runs.

**Definitions.** `St` extends the state of the transition machine ([[ref:sec-annex-d-render-motion-units]]), whose functions compute the runs, the managers and the content, with a log, the number of the current step and the microtask queue. An entry of the log has its run, the clock time and the step, and what happens (`Act`): the request, [[OnBegin]] with the start event, a call of `tick` or `css` with both arguments and its reason (`TickKind`, `CssKind`), or [[OnFinish]] with the end event. `runTransition`, `startRun`, `finishRun` and `resetRun` are the algorithms of [[ref:sec-transition-run]]; `drain` runs the microtasks (deferred configurations and the beginnings of delays); `flush` is a flush and `frame` an animation frame, which first processes the runs that are due and then calls `tick` for each run that plays. The number of keyframes is a parameter (`Ctx.kf`). `Reach` are the states after `mount` and any flushes and frames, and `S.sub r` is the log of run `r`. `Shape` says what a run has written for its phase, `Late` that a run has a deferred configuration that has not been called, so that its counterpart is not deactivated yet, and `I` is the invariant.

**Theorems.**

- `reach_ok`: the invariant holds in every reachable state, and no run is due.
- `run_delay`, `run_starts`: [[ref:transition.run.delay]].
- `run_tick`, `run_tick_end`, `run_final`: [[ref:transition.run.tick]].
- `run_easing`, `run_ends`, `easing_default`: [[ref:transition.run.easing]].
- `run_u`: [[ref:transition.run.u]].
- `request_zero`, `run_zero`: [[ref:transition.run.zero]].
- `events_order`: [[ref:transition.events.order]].
- `deactivated_no_end`, `reversed_no_end`, `reversed_no_end_plain`, `reversal_counterpart`: [[ref:transition.events.deactivated]].

`Pkg13Transitions05Examples.lean` satisfies the hypotheses with an intro that is reversed while it plays, and with a run without delay and duration.

**Simplifications.** The template has no `<svelte:element>`, and `later` content and nested `mount` calls are not shown. There are no effects that write state, so a flush never selects content again that it has begun to remove; the reverse order (one flush selects content again and removes a nested block of it) is modelled. `css`, `tick` and event handlers do not change the state. A run that is due starts or ends at the time of the next frame (or flush), in the order in which the runs are due. The tests give the fake animations of the test harness a `currentTime` that is computed from the clock, as Web Animations do, and leave out scenarios in which a run ends in the frame in which its replacement starts: these animations finish in the order of their creation and not in that of their due times.

## Context functions, keys, createContext and mounted trees {#sec-annex-d-render-pkg-15-components-06}

The modules `SvelteRender/Pkg15Components06*.lean` (package 15-components-06) state the context functions ([[ref:sec-context]]) for keys that are ECMAScript values, for `createContext`, and for several mounted trees. The subcommand `contexts` runs the definitions: `run` on the steps `flatL` of a program, and `Ctx.later` on its last state: what an effect of each context reads when it runs after the program.

**Definitions.**

- A program is a list of nodes: statements `x = ...` that call the context functions, `createContext` and its results, component instances, and `mount` calls whose body is the code of a wrapper function and the component. `flatL` gives its steps; a theorem about `run cs` for every list of steps speaks about every point of the execution of every program.
- `Val` are the values, with objects as addresses of a heap; `svz` is SameValueZero and `canon` the key that a Map stores. `createContext` allocates its key, the three functions and the Array on the heap (`created`).
- `Ctx` has the component context records with [[Parent]] and [[Contexts]]. `Ctx.getMap` is GetContextMap: it creates the map of the current context from the nearest ancestor on first use. `Ctx.sets` is the history of the `setContext` calls, which no operation reads.
- `chain` are the current context and its ancestors, up to a root context with the `context` option. `Ctx.nearest` is the value that the nearest of them has set last under a key that is SameValueZero to the given one.

**Theorems.**

- `inv_run`: at every point of every program, the map of the current context has exactly the entries that the contexts of the chain have set, in time order.
- `all_entries`, `all_order`, `all_inherited_first`: [[ref:context.all]]. `set_returns`, `set_only`: [[ref:context.set.returns]]. `read_after_set`, `same_key`, `svz_iff`, `svz_num`, `svz_types`: [[ref:context.key]].
- `create_result`, `create_fresh`, `create_distinct`, `key_secret`: [[ref:context.create]]. The last one is a statement about what a program can know: unless it reads a key of `getAllContexts()`, no variable ever holds the key of a `createContext` call.
- `create_set`, `create_get`, `create_has`, `create_missing`: [[ref:context.create.set]], [[ref:context.create.get]], [[ref:context.create.has]], [[ref:context.create.missing]].
- `mount_isolation`, `mounts_apart`, `node_leaves`, `mount_keeps`, `earlier_trees`, `wrapper_visible`: [[ref:context.mount-isolation]]. `mount_keeps` and `earlier_trees` say that the instances of the trees mounted before read in their effects (`Ctx.inEffect`) what they read without the later tree. `mount_isolation` assumes that the tree is mounted with the `context` option or while no component context is current; otherwise [[ref:component.mount.context-parent]] applies (`mount_chain`).

**Simplifications.**

- The statements run during the initialization of an instance, in a wrapper function, or outside of a component. A program has no effects or deriveds ([[ref:context.in-reaction]] is in [[ref:sec-annex-d-render-integration]]), nor async mode (`set_context_after_init`), `hydrate` or `render` with a wrapper function.
- The model says what a program prints of the Map of `getAllContexts` at once; whether it is a live view is implementation-defined, so the Map itself is not assigned. The same holds for the Map given to `mount` when a wrapper function sets context.
- Children are instances of the template of a component; instances rendered by a snippet of another component are in `xmount_read`.

## Bindings of svelte:window and svelte:document on the reactivity machine {#sec-annex-d-lean-pkg-16-special-elements-05}

The modules `SvelteRender/Pkg16SpecialElements05*.lean` (package 16-special-elements-05) put CreateWindowBinding ([[ref:sec-createwindowbinding]]) and CreateDocumentBinding ([[ref:sec-createdocumentbinding]]) on the reactivity machine of [[ref:sec-annex-d-lean]], next to an arbitrary program. `svelte-model window-bindings` runs the definitions below; `tools/lean-packages/16-special-elements-05.js` generates `90-formal-pkg-16-special-elements-05` from it.

**Definitions.**

- `App` is a program: any graph of the machine in which some effects have a role. `Role.elem` is the effect of a component instance with bindings, `Role.scr` and `Role.usr` are the effects of steps 7 and 6 of CreateWindowBinding, `Role.txt` is the effect of a text node. `setupAll`, `removeAll`, `scrEff`, `usrEff` and `txtEff` are their functions.
- What is not reactive (`Cell`) is held in sources that nothing reads with tracking: the properties of the host, whether the listeners of a binding are there, the variables `first` and scrolling and the timer of a scroll binding, the time, the text nodes, and the history of the window (`Act`: `scroll` events, moves by the host, initial reads and calls of `scrollTo` with both arguments).
- `Step` and `step`: an assignment by the program, a change of a property or of the position by the host, a dispatched event (`fire`), the passing of time (`advance`), a flush, the destruction, creation, pausing and resumption of effects. `Reach` says that steps lead to a state from a page that is mounted or hydrated (`mountVals`, `hydrateVals`).
- `App.WF`: the effects and teardowns of the program assign variables only, the deriveds are acyclic, each binding has a variable of its own.

**Theorems.** They hold for every well-formed program and every state that satisfies `Reach`.

- `outer_width`, `outer_height`, `device_pixel_ratio`, `active_element` ([[ref:svelte-window.bind.outer-width]], [[ref:svelte-window.bind.outer-height]], [[ref:svelte-window.bind.device-pixel-ratio]], [[ref:svelte-document.bind.active-element]]): the variable is the property when the element is instantiated and after each event of the table. Unlike the theorems of [[ref:sec-annex-d-render-rows-1112-thr-covers]], they do not assume that an event reports every change.
- `window_readonly`, `document_readonly`, with `prop_step` ([[ref:svelte-window.bind.readonly]], [[ref:svelte-document.bind.readonly]]): only the host changes a property that is not a scroll position.
- `scroll_initial` ([[ref:svelte-window.bind.scroll-initial]]), `scroll_event` ([[ref:svelte-window.bind.scroll-event]]).
- `scroll_write`, `scroll_flush`, `scroll_write_null` ([[ref:svelte-window.bind.scroll-write]]): exactly one call of `scrollTo` in the flush after a change made 500 milliseconds after the last activity of the binding, none for undefined and null. `calls_right`: every call in the history has the position of the window at that time on the other axis.
- `window_teardown`, `document_teardown`, with `teardown` ([[ref:svelte-window.bind.teardown]], [[ref:svelte-document.bind.teardown]]): after the destruction of an effect that contains the instance, nothing but the program assigns the variable until the instance is created again.
- `hydrate` ([[ref:svelte-window.hydrate]]): the content shows the values read from `window`, whatever the server rendered. `hydrate` states this for text nodes and `hydrate_content` for every effect of the page, such as those of an attribute or of a block, that reads the variable directly or through deriveds; `content_current` is the general statement for any completed flush.
- `good_reach` is the invariant behind these theorems. Its proof takes each operation of the machine apart into moves (`Mv`), so a statement about a flush is proved for one move. `reach_machine`: the states are states of the machine, so its theorems apply (`role_current`, `text_current`).
- `Page.wf`: the pages that the command runs are well-formed programs: bindings, text nodes, `$effect`s of the script that copy a variable, and `$effect`s of a child component that record the variable of a read-only binding when they first run. `Pkg16SpecialElements05Examples.lean`: the hypotheses are satisfiable.

**Tests.** The generated tests assert nothing that Annex E leaves to the implementation: a value that scrolls is assigned at least 500 milliseconds after the last activity of the binding, a call of `scrollTo` with the position that the window already has is not recorded, and the order in which the bindings are set up relative to the other content is observed only as far as each order gives the same result.

**Simplifications.** The effects of a component run in a flush, as in [[ref:sec-annex-d-lean]], not when they are created. The values are undefined, null, Booleans, integers, Strings and nodes. The listeners of one event are called in the order of the bindings, with no code of the program between them. In a flush the time does not pass, and the host moves the window only when `scrollTo` is called, to any position (`App.land`). The implementation considers the window to be scrolling for a fixed time (`App.busy`), at most 500 milliseconds in `scroll_write`. The theorems about a flush assume that the program does not assign the bound variable in it, or, for `scroll_write`, no other value; and, for the scroll bindings, that the instance is not created again in it. A binding assigns its variable directly: a function binding is covered only when its functions read and assign a variable, as in the generated tests, and stores are not modelled. The claiming of nodes in hydration is not modelled.

## Times at which listeners are added and removed {#sec-annex-d-lean-pkg-12-events-05}

The modules `SvelteRender/Pkg12Events05*.lean` (package 12-events-05) model when the listeners of event attributes, of bindings and of `on` are added and removed: at instantiation, at a Flush or a microtask checkpoint, at an update of an if block, at `unmount`, and when `mount` or `hydrate` fails. The document and the dispatch are those of [[ref:sec-annex-d-lean-pkg-12-events-01]]. `svelte-model event-timing` runs the definitions below; `tools/lean-packages/12-events-05.js` generates `90-formal-pkg-12-events-05` from it.

**Definitions.**

- `Tm` is a component template: elements with event attributes, bindings, and actions and attachments that dispatch events or add listeners; special elements; if blocks; components, whose script may throw; an expression that throws; a place where the server-rendered HTML differs.
- `Page` is a page with its mounted components (`World`), each a tree of live effects (`Live`). `Page.step` performs one operation of a program (`WOp`): the creation of a mount target, `mount`, `hydrate`, `unmount`, a write of a state variable, a microtask checkpoint, a Flush, a dispatch, `on` and the function that it returned. `Reach dl n P`: operations lead to `P`; `n` is the fuel of a Flush.
- `addManaged` is AddManagedListener ([[ref:sec-addmanagedlistener]]). The parameter `dl` gives the types that the implementation delays, among those that may be delayed (`mayDelay`); the requested listeners wait in a queue until `drain`. `M.ms` are the managed listeners of a node that are requested and not removed, whether they were added or not.
- `build` instantiates a template, `upd` updates the if blocks ([[ref:sec-if-block]]), `destroy` is DestroyEffect ([[ref:sec-destroyeffect]]), `runActs` runs the actions and attachments of new elements, `round` and `flush` are Flush ([[ref:sec-flush]]).
- A unit (`It`) is a live element, or a live instance with its special elements, with its event attributes and the listeners that its destruction removes. Units and listeners are numbered in the order of their creation.
- `Reached` says that an event called the handler of an event attribute, or that a call made before prevented it.

**Theorems.** They hold for every page that a program can reach, every program after it, and every `dl`.

- `page_step`: every operation keeps the invariant `Inv`: each managed listener belongs to user code or to an event attribute, to that of a live unit if its destruction removes the listener; each event attribute of a live unit has its listener or its delegated handler; the listeners of a node are in the order of the requests, those of bindings first. `Tr` says what the operations leave of an earlier page: a removed listener does not come back, and every dispatch happens on a page with the invariant.
- `attach_timing` ([[ref:event.attach.timing]]), `before_actions` and `attached_before_actions` ([[ref:event.attach.before-actions]]), `after_bindings` and `observes_binding` ([[ref:event.attach.after-bindings]]).
- `teardown_media` ([[ref:event.attach.teardown-media]]): the listeners of a destroyed media element or instance are gone, and no later event calls them; `teardown_unit` states it for every managed listener of the unit. `unmount_destroys` and `if_destroys` say which operations destroy effects.
- `listener_added`, `on_reached`, `removed_never` ([[ref:event.managed.pointer-timing]]).
- `parent_listeners_first`, `parent_first` ([[ref:event.special.parent-first]]).
- `failed_mount`, `not_mounted`, `mounted_once` ([[ref:event.special.failed-mount-teardown]]).

**Simplifications.** An if block is the only block. Spread attributes and `svelte:element` are not modelled here, so neither is a listener that an update of such an element adds or removes: [[ref:sec-annex-d-lean-pkg-12-events-08]] has them. The tests `*-spread` run the same programs with spread attributes. A handler has no effect other than stopping propagation, so it does not add listeners or write state; the listeners of bindings write state. Bindings, actions and attachments are on regular elements, not on special elements. An update that throws ends the program of the model. An action runs once and has no teardown.

## Actions: ApplyAction (package 14-element-directives-05) {#sec-annex-d-render-pkg-14-element-directives-05}

`SvelteRender/Pkg14ElementDirectives05*.lean`, subcommand `apply-action`, generated tests `90-formal-pkg-14-element-directives-05`.

**Definitions.**

| Lean | Specification |
|---|---|
| `refExpr`, `evalRef`, `refOf` | ActionReference: the member expression of a directive name, its evaluation with optional chaining, and its value with the this value |
| `applyUse` | steps 1.a to 1.c of [[ref:sec-applyaction]]: parameter expression, reference, call, reads of `update` and `destroy`, first run of the update effect |
| `reevalUse`, `safeEq` | a later run of the update effect, SafeEquals |
| `tearUse` | the teardown that invokes `destroy` |
| `Page`, `Op`, `step`, `run` | the host element with all its `use:` directives, in an `{#if}` block and optionally an error boundary; changes, removal with n outros, end of an outro, resumption, unmount |

All are generic in the oracle for ECMAScript (`JsOracle`, `JsHost`); `actionOracle` is the one of the subcommand, and `actionLaws` proves the laws (`Laws`) that some theorems assume.

**Theorems.**

- `name_member`, `refOf_dot`, `refOf_opt`, `chain_ends`, `name_computed`, `isAsciiName_spec`, `refOf_actionRef` ([[ref:use.name.member]], [[ref:use.name.optional]], [[ref:use.name.computed]]).
- `use_call`, `use_call_throws`, `use_call_sources`, `use_applied`, `use_member_called`, `use_computed_called` ([[ref:use.call]]); `use_nullish`, `use_optional_nullish` ([[ref:use.nullish]]); `use_not_callable` ([[ref:use.not-callable]]).
- `use_return_ignored` ([[ref:use.return.ignored]]); `use_modifiers`, `use_modifiers_rules` ([[ref:use.modifiers]]).
- `use_update_comparison`, `use_update_first`, `use_update_object`, `use_update_only`, `use_update_called` ([[ref:use.update.comparison]]); `use_update_absent_value`, `use_update_absent_property` ([[ref:use.update.absent]]).
- `use_destroy`, `use_destroy_iff`, `use_destroy_outros`, `remove_log`, `use_destroy_throws`, `use_destroy_read`, `use_destroy_removal`, `use_destroy_mount`, `use_destroy_own`, `step_boundary` ([[ref:use.destroy]]).
- `life` (the events of a directive in the whole life of the page, for every oracle) and `use_multiple` (they are those of the page with that directive alone) ([[ref:use.multiple]]).

**Simplifications.**

- Which parameter expressions a change re-evaluates is an input of the operation; tracking and DeepReadState are not modelled here.
- A page has one life of the element, and there are no changes while the element is leaving.
- `use_multiple` assumes that no exception is thrown and that the heap of the oracle has one value, so that calls of one action do not change what another one sees.
- A user effect that throws after it created its update effect (a throwing getter `destroy`) keeps no applied state.
- In the oracle of the subcommand, objects have no identity (`===` compares their descriptions) and there is no NaN. The theorems do not depend on it.

## crossfade and flip {#sec-annex-d-render-pkg-21-stdlib-motion-05}

`SvelteRender/Pkg21StdlibMotion05*.lean` prove what [[ref:sec-transition-crossfade]] and [[ref:sec-animate-flip]] say, about the source of the reference implementation as [[ref:sec-annex-d-render-pkg-21-stdlib-motion-03]] evaluates it.

### Definitions {#sec-annex-d-render-pkg-21-stdlib-motion-05-defs}

- `Ev` is an event that the page or the user can observe: a read of the rectangle or of the computed style of an element, and a call of a function with its arguments. `callEvs` gives the events of a call of a function of the source, in order.
- `Obj` is an object with its prototype chain. `Obj.get` is Get, `Obj.forIn` the walk of for-in, in which a property that is not enumerable hides an inherited one, and `Obj.rest` the object rest pattern.
- `Prog` are the statements of the function `transition` inside `crossfade`, and `runProg` executes them on the two maps. `makeTerm` and `pairTerm` are the source as terms. `callT` is a call of `send` or `receive`, and `callDeferred` a call of a deferred configuration. The objects of the user can change between the two.
- `normKey` maps a value to the key that a Map stores (SameValueZero). `Only` says that one entry of one map has changed and nothing else.
- `flipFn` is the source of `flip` as a term. `Page` adds the client size, `currentCSSZoom` and the parent of an element to the host; `getZoom` is `get_zoom` of the source, and the relation `EffectiveZoom` is the clause.
- `Axis.offset` and `Axis.ratio` are the formulas of steps 4 to 10 for an arithmetic: that of Number values, with which the source is compared, or that of a field, in which they have their geometric meaning.

### Theorems {#sec-annex-d-render-pkg-21-stdlib-motion-05-theorems}

- `crossfade_pair`: [[ref:lib.transition.crossfade.pair]]; that no layout is read is the statement that the list of events is empty.
- `crossfade_counterpart`: [[ref:lib.transition.crossfade.counterpart]], in every state of the maps; `crossfade_flush` follows a pair of nodes through a flush, in either order of the deferred configurations. `crossfade_key_now` says without a hypothesis on the key that the entries under the key that the parameters object has now are used, as in the reference; an example shows that this differs from the clause if the key has changed, which Annex E leaves to the implementation.
- `crossfade_css`: [[ref:lib.transition.crossfade.css]].
- `crossfade_params`, `crossfade_merge`, `crossfade_events`: [[ref:lib.transition.crossfade.params]], for objects with any prototype chains.
- `crossfade_fallback`, `crossfade_no_fallback`: [[ref:lib.transition.crossfade.fallback]] and [[ref:lib.transition.crossfade.no-fallback]].
- `flip_config`, `flip_duration`, `flip_css`, `flip_translate`, `flip_scale`, `flip_zoom`: [[ref:lib.animate.flip.config]], [[ref:lib.animate.flip.duration]], [[ref:lib.animate.flip.css]], [[ref:lib.animate.flip.translate]], [[ref:lib.animate.flip.scale]] and [[ref:lib.animate.flip.zoom]], for every parameters argument other than `null`. `getZoom_spec`: the loop of the source computes EffectiveZoom.
- `flip_box`: in exact arithmetic, on both axes and for every zoom other than 0, the edges of the element at the progress *t* are the interpolation of the edges of its old and its new box. `offset_meaning` and `offset_zoom` are the meaning of the offset and of the division by the zoom. They extend `flip_first` of [[ref:sec-annex-d-render-motion]], which has one axis, the progress 0 and a zoom of 1.

### The command `crossfade-flip` and generated tests {#sec-annex-d-render-pkg-21-stdlib-motion-05-tests}

`svelte-model crossfade-flip` runs `crossfade`, `callT`, `callDeferred`, `flip` and `cssText`. `tools/lean-packages/21-stdlib-motion-05.js` compares the terms with the parsed files, and the results, the texts of `css` character for character, the order of the layout reads and the calls of the user's functions with the real modules in Node.js on 600 pseudorandom programs and 600 pseudorandom calls of `flip`. It writes `tests/suite/90-formal-pkg-21-stdlib-motion-05`.

### Simplifications {#sec-annex-d-render-pkg-21-stdlib-motion-05-simplifications}

- Those of [[ref:sec-annex-d-render-pkg-21-stdlib-motion-03]], except that the maps of `crossfade`, its fallback and the deferred configurations are modelled here.
- The term of `flip` is normalized: values that the source reads from the element are variables that a call binds, the constants inside `css` are replaced by their initializers, and the call of the default of `duration` by its body.
- The theorems on deferred configurations assume that the `key` of the parameters object is the same when the deferred configuration runs. The source reads it at every operation, the clause once; `crossfade_key_now` is without the assumption.
- Properties have no getters, and Symbol keys do not occur. `crossfade` is called with an object. The order of the entries of a map, which nothing reads, is not modelled.
- `flipEvs` does not contain the reads of the computed zooms; the generator checks that they come after that of the element.
- Where a transformed element is drawn (`place`) is the geometry of CSS Transforms, an external standard.

## The evaluation of the tests and the kept content of if and key blocks {#sec-annex-d-render-pkg-09-control-flow-07}

`SvelteRender/Pkg09ControlFlow07.lean` models if and key blocks as an incremental machine: an effect runs in a flush only when a signal that it read has changed, and everything that happens is recorded in a log. `Pkg09ControlFlow07Chain.lean`, `Tree`, `Blocks`, `Origin`, `Inv`, `Steps`, `Content` and `Once` (with the same prefix) prove the invariants, `Pkg09ControlFlow07Reqs.lean` and `Pkg09ControlFlow07Idle.lean` the requirements. `Pkg09ControlFlow07Axioms.lean` audits every theorem; `Pkg09ControlFlow07Examples.lean` has build-time checks and examples that satisfy the hypotheses.

### Definitions {#sec-annex-d-render-pkg-09-control-flow-07-defs}

- `Store`: the signals, with a value and a version that changes when the signal changes. `Ex`: an expression, as the reads that it makes, which depend on the values read before. `Memo`: an evaluation, with the signals that it read and their versions.
- `Tpl`: templates of texts, attributes, elements, components with `$effect.pre` and `$effect`, and if and key blocks (`Tpl.ifb`, `Tpl.keyb`), nested in any way.
- `chain`: the evaluation of the tests of a block. A reached test that was evaluated before and for which nothing has changed is evaluated again or reused as an arbitrary policy `pol` says ([[ref:sec-createifblock]], EvaluateIfTest).
- `mount`, `upd` and `updS` (steps 2 to 4 of [[ref:sec-updatebranchslot]]), `post` (the user effects), `fin` (the end of the outros of a branch), `server`: the operations, which give the new tree and the events `Ev`.
- `Reach t σ W`: `W` is reached from the mount of `t` by any sequence of assignments, computations of deriveds, flushes with any policies, and ends of outros.
- `Kept`: the content has the same nodes, effects, instances and blocks, and a part is updated, once, exactly if a signal that it read has changed. `Anew`: the content is created again, each part of it once, in the order of [[ref:key.change]].

### Theorems {#sec-annex-d-render-pkg-09-control-flow-07-theorems}

- `if_test_order_mount`, `if_test_order`, `if_test_order_server` ([[ref:if.test-order]]): the first run, every later run, and the server evaluate tests in source order, and a test only if every earlier one is falsy.
- `if_test_reevaluation`, `if_test_evaluated_iff` ([[ref:if.test-reevaluation]]): a reached test is evaluated if it was not evaluated before or if a signal that it read has changed; otherwise the policy decides. `chain_must` states the first half for one run and arbitrary earlier evaluations, which includes tests that also read signals inside `untrack`.
- `if_same_branch` ([[ref:if.update.same-branch]]), `key_same` ([[ref:key.same]]): the content is `Kept`.
- `kept_nested`, `block_idle` (the same requirements): a block nested in a kept content is still rendered, and if it does not run, its content is `Kept` in turn.
- `mount_born`, `upd_born`, `tears_once` ([[ref:key.change]]): each part of a new content is created once, and each teardown of a destroyed content runs once.
- `key_change`, `key_change_finish` ([[ref:key.change]]): the content is `Anew`, and old content with outros is destroyed when they have finished. The case of [[ref:key.resume-outro]] is excluded by a hypothesis.
- `key_legacy_object`, `key_legacy_other` ([[ref:key.legacy-object]]): in legacy mode each run with an object key creates the content anew; an equal function or primitive keeps it.
- `block_runs_iff`: a block that is still rendered runs in a flush exactly when a signal that its tests read has changed.

### The command `block-log` and generated tests {#sec-annex-d-render-pkg-09-control-flow-07-tests}

`svelte-model block-log` mounts a template and runs steps, and gives after each the HTML, the log, the identities of the elements, and the elements in which something is written. `tools/lean-packages/09-control-flow-07.js` writes `tests/suite/90-formal-pkg-09-control-flow-07` (30 tests, 6 of them pseudorandom). All pass against the reference implementation. A reuse that is implementation-defined is an optional entry of the log. An element that is kept and contains only text must keep its text nodes as well.

### Simplifications {#sec-annex-d-render-pkg-09-control-flow-07-simplifications}

- Expressions, effects and teardown functions write no state and do not throw, and all their reads are tracked. Every effect has a teardown function, and no effect is created inside an effect.
- The content of a block consists of the parts named above: there are no each or await blocks, snippets or boundaries.
- A branch has outros when it contains an element with an outro that is not inside a nested block. The end of the outros is an operation that can happen at any time.
- The command computes every derived after each assignment. The reference does not compute one that nothing reads, so a value that it would have had in the meantime is no change of it; in the tests a text reads each derived.
- A text that shows `NaN` is not generated: the reference writes it again whenever another part of the same template changes.

## Rendered snippets with state and effects {#sec-annex-d-render-pkg-10-template-tags-06}

The modules `SvelteRender/Pkg10TemplateTags06*.lean` (package 10-template-tags-06) state what a render tag shows, what the body of a snippet sees, how an instance of a body changes in a flush, and that the instances of a snippet are independent. The core semantics has only identifiers as callees and no state or effects in a snippet body; this model has both. The subcommand `snippet-instances` runs its definitions (`mF`, `St.write`, `uF`, `sF`) on the abstract syntax of a template (`Cmd.frag`).

**Definitions.**

- `Rd`: an expression without side effects, as the reads of names that it performs and its completion; `eval` evaluates it in a scope with the present values of the state cells and gives the signals that it read. The callee of a render tag is any such expression.
- `Bnd`, `Env`: a scope binds a name to a state cell, a snippet, or a reactive read with its own scope. `paramScope` is the snippet scope of [[ref:sec-rendersnippet]]: a parameter is a read of its argument in the scope of the render tag. `openF` creates the scope of a fragment; its snippet blocks, at any position, close over the whole scope.
- `mF`, `uF`: instantiation, and the run of the effects of an instance in a flush. An instance (`In`) has identities for its DOM nodes and attachments, its scopes, and the state cells of its declaration tags; the log has the runs and teardowns of the attachments. `Reach`: the instances after a mount and any number of assignments and flushes. `sF`: the server output.
- `ShF`: an instance shows the values that a template has with the present store. `Frag`: a fragment in an instance, at any depth. `Within`: a scope lexically inside another one, with the names declared in between.

**Theorems.**

- `reach_shows`: every reachable instance shows the present values. `tag_renders`: [[ref:render.renders]], [[ref:snippet.render.body]]. `param_value`, `param_read`: [[ref:snippet.params.values]].
- `flush_in_place`: [[ref:render.args-reactive]], [[ref:snippet.params.reactive]].
- `instances_separate`, `state_separate`: [[ref:snippet.render.instances]]. They use `reach_distinct` (identities and state cells are pairwise different), `reach_sep` (no scope around a fragment sees the state that its content creates), `update_same` (an instance that sees no changed state stays as it is) and `update_events` (a flush runs only effects of the instance or new ones).
- `flush_at`, `component_in_place`, `component_separate`: the same for a flush of the whole component and a render tag in any fragment. `Stay` says that the blocks around the fragment show what they showed; `Frag.stay` derives it when only state of the content of the fragment is assigned.
- `reach_logged`, `effect_current`: the last event of every attachment is a run with the present value of its expression.
- `within_read`, `binding_read`: [[ref:snippet.scope.closure]]. `renders_declared`, `Cmd.frag_snippet`, and `init_reads_snippet` for the expressions of const tags and declaration tags: [[ref:snippet.scope.hoisting]]. `renders_itself`: [[ref:snippet.scope.recursion]]; that a recursion ends is `recursion_terminates` of [[ref:sec-annex-d-render-pkg-15-components-05]].
- `mount_server`, `server_tag`, `server_client`, and `ssr_tag` of `SvelteSSR/Pkg10TemplateTags06.lean`: [[ref:render.server]], [[ref:snippet.server]].
- `core_tag`, `core_mount`, `core_update`: the place of a render tag in the core semantics.

**Simplifications.** The theorems are about runs that complete: the recursion is bounded, and an exception ends a run. Expressions have no side effects, except the assignments of handlers, and arrays and objects have no identity. An attachment runs again when a signal that its expression read yields another value. Each blocks have no key; a const tag, an item and an index are one derived signal each, a snippet parameter is not memoized. Declaration tags declare one variable with `$state`. In the executable, a default value inside a destructuring pattern does not see the names that the same pattern binds.

## Bound selects and form reset {#sec-annex-d-render-pkg-11-06}

`Pkg11Bindings06.lean` and `Pkg11Bindings06{Page,Command,Marks,Frame,Inv,Settle,Select,Reset,Due,Default,Examples,Axioms}.lean`; command `bindings-forms`; generator `tools/lean-packages/11-bindings-06.js`.

**Definitions.** An option `Opt` has the value that the runtime remembers for it, its `value` attribute, its text, its disabledness, its `selected` attribute, its selectedness and its dirtiness; `Opt.ov` is the option value. `askReset`, `choose`, `setSelAttr` and `resetOpts` are the algorithms of HTML for the selectedness. `selectOptions` is [[ref:sec-selectoptions]], `readSel` is ReadSelection of [[ref:sec-bindselectvalue]], and `applyDefault` applies a `defaultValue`. A `SelCtl` is a `select` of the template, whose options are a function of the state; `renderOpts` updates its elements by key, and `touched` says whether the runtime observes the update. An `FPage` adds the selects, the queued microtasks, the warnings and a counter of new objects to the page of [[ref:sec-annex-d-render-pkg-11-05]], whose inputs it uses. `selEffect`, `changeSel` and `observe` are the parts of the binding of a `select`; `resetForm` runs the listeners of a `reset` event and the reset algorithm of the host, and queues the reset handlers (`handler`) of all controls of the form. `mount`, `flush`, `drain`, `tick` and `run` are the machine.

**Theorems.** `reach_inv` gives the invariants of a `select` in every page that a mount and a run reach, and `reach_born` that the arrays and FileLists that bindings create are new. On these pages: `option_text_value` ([[ref:bind.select.option-text-value]]), `change_event` ([[ref:bind.select.change-event]]), `multiple_match` and `multiple_change` ([[ref:bind.select.multiple]]), `multiple_invalid`, `multiple_invalid_mount` and `multiple_invalid_mount_sel` ([[ref:bind.select.multiple-invalid]]), `selection_match` and `options_change` ([[ref:bind.select.options-change]]), and `default_marks`, `default_precedence` and `default_initial` ([[ref:bind.select.default-value]]). `reset_handlers` states that after a reset each binding of the form assigns one value (`ResetVal`), which `value_form_reset`, `checked_form_reset`, `group_form_reset`, `files_form_reset` and `select_form_reset` give for each kind ([[ref:bind.value.form-reset]], [[ref:bind.checked.form-reset]], [[ref:bind.group.form-reset]], [[ref:bind.files.form-reset]], [[ref:bind.select.form-reset]]); `form_reset_canceled` is [[ref:bind.form-reset.canceled]]. These theorems are for a reset while no flush is due (`ResetOf`). `due_reset` is for a reset directly after assignments, edits and choices ([[ref:bind.form-reset.pending-flush]]): the flush comes first, and each handler assigns what the page after it gives (`SeenVal`); by `due_reset_options` the options of that page are those of the current state. `micro_run` says that a run with this order of the microtasks is a run with flushes inserted, so that the other theorems hold of it.

**Simplifications.** The page is mounted on a client, not hydrated; each element has one binding, and none is a content binding. The controls and their forms are fixed; only the options change. The template `selected` attributes are static. Radio buttons of one name are one group of the host whatever their form is. At the mount, and after an update that inserts or moves options, the host runs its selectedness setting algorithm once, on all options. (The reference inserts the options of blocks after the others, so without a `selected` option the browser may have selected an option after a block before the options of the block are there.) The options of the mount are not observed. The microtasks that wait before a tick run before its flush, except that a flush that was due when a form was reset comes first (`micro`). The theorems about the selection after a run suppose that option values change only through `value` attributes (`Steady`), which are the changes that the runtime observes.

## Static rules of event attributes, and event attributes of components {#sec-annex-d-lean-pkg-12-events-06}

The modules `SvelteStatic/Pkg12Events06*.lean` and `SvelteRender/Pkg12Events06*.lean` (package 12-events-06) state the static semantics of event attributes ([[ref:sec-event-attributes-static-semantics]], [[ref:sec-event-attributes-early-errors]], [[ref:sec-event-attributes-warnings]]) for every component, all options and all answers of the oracles, and what the `on`-prefixed attributes of components do ([[ref:sec-event-callback-props]]). `svelte-model check-events` and `svelte-model component-events` run the definitions; `tools/lean-packages/12-events-06.js` generates `90-formal-pkg-12-events-06` from them.

**Definitions.**

- `checkEvents` is `check` with `attribute_invalid_event_handler`, `mixed_event_handler_syntaxes` and `attribute_global_event_reference` computed by `templateRules` and `mixedRule`. `check` differs from the clauses in three points: it takes slot elements and title elements for regular elements, it looks through one pair of parentheses and no TypeScript syntax around a handler expression, and it does not see the `let:` directives of the element itself. `checkEvents_other`: all other codes are those of `check`.
- `PlaceAt st c up ns env` says that `ns` is a fragment of the template of `c` in the nodes `up` with the scopes `env`; it is defined on the template, without the walk of the model. `EventAttribute`, `HandlerExpression`, `IsIdentifier`, `PlainElement`, `TargetElement` and `tagScopes` are the notions of the clauses.
- `unquote c` is `c` without the quotes around the single expression of each attribute whose name starts with `on`; `mapOn` rewrites these attributes at any depth.
- `run` runs a program of components (`Program`): components that destructure props and may spread rest props, elements with event attributes, component elements, texts, and if blocks on flags of a module. A handler records a label, calls a prop, passes a prop to other code, or flips a flag. `Def.uses` says that the text of a component uses a prop.

**Theorems.**

- `visits_place`, `place_visits`: the walk of `check` visits exactly the places of the template, with their scopes, ancestors and ignore comments.
- `invalid_handler_iff`, `mixed_iff`, `global_reference_iff`: each code is reported exactly in the cases of its requirement. `no_expression_iff` lists the values that are no expression value; `undeclared_iff`, `declared_scope`, `place_scopes` and `declared_let` say what counts as a declaration; `event_code_cause`: none of the codes is about a component element.
- `isEvent_iff`, `other_case`, `other_case_rules`, `other_case_lower`: the prefix `on` is matched case-sensitively, and an attribute with another case of the prefix is an ordinary attribute.
- `check_unquoted`, `checkEvents_unquoted`, `lowerComponent_unquoted`: with and without the quotes, a component has the same diagnostics and the same lowered template, which the client model and the server model read.
- `shorthand_name`, `shorthand_event`, `shorthand_accepted`: in every accepted source text, `{onclick}` is an event attribute named `onclick` with the handler expression `onclick`. `checkEvents_longhand`: it has the same diagnostics as `onclick={onclick}`. `lowerComponent_longhand`: and the same lowered template. `event_lower`: each of the forms `{e}`, `"{e}"` and `{onclick}` is lowered to a listener with the handler expression.
- `unused_prop`: if a component does not use a prop, nothing that a run shows depends on what is passed as this prop; `never_called`, `unreached_never_called`: so no event calls a function that is passed only there, also through components that hand it on. `call_has_use`: everything that an event does is done by an attribute for the type of this event, on an element of its path, of the component that has this element in its template: by a statement of its own, by a use of a prop in this attribute, or by spread rest props. `other_type_never_called`: so a component that uses a prop for one type of event does not get it called by others. `prop_value`, `component_is_body`: the attributes of a component element are the values of the props of these names and nothing else.

**Simplifications.** `check` does not compute the warning `attribute_quoted` ([[ref:attr.warning.quoted]]), so `check_unquoted` does not speak about it. In `run`, a handler is a list of actions and not JavaScript code, every event bubbles, no handler stops an event, and handlers run in the order of the phases without delegation (delegation is modelled in [[ref:sec-annex-d-lean-pkg-12-events-01]]); a value on an element that is not a function adds no handler. `Def.uses` is a condition on the text of the component: a use in code that never runs also counts.

## Styles of a transition run {#sec-annex-d-render-transition-styles}

`Pkg13Transitions06*.lean` of SvelteRender (package 13-transitions-06) state which styles the transition runs give to their elements, and when `css` is called ([[ref:sec-transition-run]], [[ref:sec-parsetransitioncss]]), for the machine of [[ref:sec-annex-d-render-transition-log]]. The subcommand `transition-styles` computes the styles after each step.

**Definitions.** `parseTransitionCss` is ParseTransitionCss and `transitionKeyframes` is TransitionKeyframes. `Host` has what is left to JavaScript and to Web Animations: the texts that the `css` functions return, and the interpolation of two values, of which only the values at the two ends are fixed. `keyframeValue` is the value that a keyframe effect gives to a property at a fraction of its duration, for equally spaced keyframes. `runValue` is the value that a run gives in a state, computed from the calls of `css` in its log: `css(0, 1)` during the delay of an intro without a counterpart, the keyframe effect at the elapsed time while the run plays, its last keyframe after it has finished, and none once it is aborted. `elValue` combines the runs of an element: the animation that was created last wins. The invariant `V` relates the runs to the managers (the counterpart of an intro that waits is not aborted; an intro in progress is the [[IntroRun]] of its manager; an intro that has called [[OnFinish]] is aborted), and `TI` says that each transition of a unit that is being removed has an outro run that is not aborted.

**Theorems.**

- `reach_rest`: both invariants hold in every reachable state.
- `parse_decls`, `parse_lookup`: [[ref:transition.run.css-parse]].
- `run_css`, `run_css_identity`, with `keyframeValue_at` and `keyframeValue_between`: [[ref:transition.run.css]].
- `css_upfront`, `css_no_later`: [[ref:transition.run.css-upfront]].
- `run_fill`, `intro_gone`, `outro_stays`: [[ref:transition.run.fill]].
- `intro_waits`, `intro_replaces`, `outro_waits`: [[ref:transition.run.intro-initial-state]].
- `reach_rep`: a run is deactivated only by a run that replaces it; from it `intro_fin` (a finished intro gives styles only while an outro that replaces it waits, [[ref:transition.run.fill]]), and `replaced_gone` (the effect of a replaced run ends when its replacement starts, [[ref:transition.run.intro-initial-state]]).
- `elValue_only`, `elValue_run`, `elValue_own`: the styles of an element from those of its runs.

`Pkg13Transitions06Examples.lean` satisfies the hypotheses with states of the example of [[ref:sec-annex-d-render-transition-log]], whose styles the kernel computes.

**Simplifications.** Those of [[ref:sec-annex-d-render-transition-log]]. `css` depends on its two arguments only. Shorthand properties and the validity of values are left to CSS. The executable interpolates a number that is followed by the same unit in both values; other values change in the middle. The tests read the inline style, to which the fake animations of the test harness write, compare numbers with the precision that jsdom keeps, and interpolate for the number of keyframes that the implementation has chosen.

## The current component context in reactions, late calls and mounted trees {#sec-annex-d-render-pkg-15-components-07}

The modules `SvelteRender/Pkg15Components07*.lean` (package 15-components-07) state which component context is current ([[ref:sec-currentcomponentcontext]]) wherever user code runs, and what the context functions, the lifecycle functions ([[ref:sec-lifecycle-functions]]) and `mount` ([[ref:sec-component-mount]]) do there. The subcommand `context-run` runs the definitions (`play`).

**Definitions.**

- A program (`Stmt`) has calls of the context functions and of `onMount`, `onDestroy`, `beforeUpdate` and `afterUpdate`, states, deriveds, `$effect`, `$effect.pre`, expressions and `if` blocks of a template, actions, attachments, component elements with content, `{@render children()}`, functions of other modules, event handlers, a top-level `await`, and `mount` calls, nested in any way.
- The machine (`step`) is a small-step machine with a control stack (`Instr`). InstantiateComponent, `mount` and UpdateReaction save the previous component context in the instruction that restores it. The context records and GetContextMap are those of [[ref:sec-annex-d-render-pkg-15-components-06]]; a record also has the mode of the component, [[Initialized]] and the effect in which the instance was created.
- A reaction (`Reac`) has the component context that was current when it was created. Effects and deriveds run again when a version that they have read has changed; a flush visits the effect tree in order, first the render effects and then the user effects.
- `Reach` are the states that a program can reach by steps and events, and `Later` the states that follow a given one. `act` reads off the control stack what the running code is part of: the initialization of an instance, a run of a reaction, an instance script after an `await`, or nothing.
- `Settled`: for a context and each of its ancestors that has called a context function, no ancestor of it has set an entry after its first call. Without it, what the descendant reads is implementation-defined ([[ref:sec-getcontextmap]]). An entry that an ancestor sets after the creation of a descendant, but before the first call of the descendant, does not violate it.

**Theorems.**

- `current`: at every point, the current component context is that of the innermost activity on the control stack, and null when there is none; so every operation restores what was current before it. `inv_reach` is the invariant behind it, which includes that the map of every context has the entries of its chain.
- `reaction_context`, `effect_context`, `derived_context`, `in_reaction`, `reaction_reads`: [[ref:context.in-reaction]]. `effect_context` also covers the `$effect`s of a script, which are created at the end of the initialization. `render_snippet`, `snippet_content`, `snippet_read`, `snippet_expression`: [[ref:context.snippet-content]].
- `set_async`, `set_after_init`, `set_during_init`, `set_sync`: [[ref:context.set.after-init]].
- `lifecycle_outside`, `handler_act`, `call_act`: [[ref:lifecycle.outside]]. `legacy_only_init`, `server_nothing`, `server_no_effects`: [[ref:lifecycle.legacy-only]].
- `during_init`, `during_init_anywhere`, `hook_in_reaction`, `hook_runs`, `destroyed_with`: [[ref:lifecycle.during-init]], for calls of the script, and of a derived or the template during the initialization. The effect of the call belongs to the instance, and is destroyed with the effect in which the instance was created.
- `mount_context_parent`, `mount_root`, `chain_child`: [[ref:component.mount.context-parent]].

**Simplifications.**

- Every call of a context or lifecycle function is in a `try` statement of its own, so an error does not leave the calling function. Keys and values are literals; other keys, `createContext` and wrapper functions are in [[ref:sec-annex-d-render-pkg-15-components-06]].
- The only blocks are `if` blocks without an else branch, whose condition is the parity of a state, and the only snippet is `children`. There are no transitions, error boundaries, async deriveds, or template content that waits for the instance script. A state is a counter; a derived always has a new value when it is evaluated.
- The update signals of `beforeUpdate` and `afterUpdate` ([[ref:sec-legacy-lifecycle-client]]) are not modelled, only the reads of the callbacks themselves. An `onMount` callback that a legacy component registers after its script, during its template, becomes an effect of its own.
- During server rendering the callbacks of `onDestroy` are not run ([[ref:lifecycle.ondestroy.server]] is modelled elsewhere).
- The order of the effects of different mounted trees in one flush is not specified; the random tests do not compare it.

## svelte:head and document.title on the client {#sec-annex-d-lean-pkg-16-special-elements-06}

The modules `SvelteRender/Pkg16SpecialElements06*.lean` (package 16-special-elements-06) model `document.head`, the target and `document.title` for [[ref:sec-svelte-head-client]] and [[ref:sec-svelte-head-title-client]]. `svelte-model head-title` runs the definitions below; `tools/lean-packages/16-special-elements-06.js` generates `90-formal-pkg-16-special-elements-06` from it.

**Definitions.**

- `Node` is a template: elements, title elements (`Part`: text and expression tags), blocks that have a branch for each key that an expression gives (if, each, key, dynamic component), components and `svelte:head`. An expression (`Rd`) reads variables one after another, and what it reads may depend on what it read before.
- `Dom` has the list of the child nodes of `document.head`, of the target and of each element. The functions insert a node before another one, append a node to `document.head` or to the target, and remove nodes. That content stays at its place is therefore a theorem.
- `mkN`, `mkL`, `mkHeads` and `frag` are InstantiateFragment ([[ref:sec-instantiatefragment]]) and InstantiateHead ([[ref:sec-instantiatehead]]): a component instantiates its `svelte:head` first, and a fragment its title elements after its other nodes.
- `World.flush`: the traversal (`loopB`) runs the block effects whose dependencies changed and collects the effects of title elements that have to run, a new one when it is created and another one when the traversal is at it; then they run in the order of the collection and assign `document.title` (`Doc.assign`). `log` is the history of the assignments.
- `step`: an assignment of a variable, a mount or hydration, an unmount, a flush, an insertion into `document.head` by another program, and `last`, which moves the effect tree of a mount behind the others: the order in which a flush traverses the trees is implementation-defined ([[ref:sec-resolveroots]]), and with `last` every order is possible in every flush. `Reach` says that operations lead to a state.

**Theorems.** They hold for every template and every state that satisfies `Reach`.

- `mount_head`, `head_only` ([[ref:svelte-head.client.insert]]); `head_order`, `head_before`, `head_sorted` ([[ref:svelte-head.client.order]]): `document.head` is the sequence of what was put into it, each with its present content at its place; a new `svelte:head` element comes at the end.
- `unmount_head`, `flush_destroy` ([[ref:svelte-head.client.destroy]]): an unmount removes exactly the nodes of the instance; a component instance that a block destroys leaves no node in `document.head`.
- `title_current`, `title_updated`, `title_shown`, `title_alone` ([[ref:svelte-head.title.client]]): after a flush each title element has assigned its present title text, and `document.title` is that of the one whose effect ran last.
- `flush_shows` ([[ref:svelte-head.client.insert]], [[ref:svelte-head.client.destroy]], [[ref:svelte-head.title.client]]): from a mount on, after every flush the instance has exactly the head content, the other nodes and the title texts that the template gives for the present values (`outN`), in tree order, whatever happened in between.
- `title_mount_clean` ([[ref:svelte-head.title.client-several]]): after a mount or hydration in a page with nothing to run, and the flush that follows, the effects of all its title elements have run in the order of instantiation, and `document.title` is the title of the server output, for every order of the effect trees. `title_mount`: in any other page, if the new tree is traversed last. `first_runs_pending`, `first_runs_new`, `first_runs`: the first runs of title elements are in the order of instantiation for those of one mount if no block has to change, and for those that one flush instantiates.
- `Ex.late_order`, `Ex.other_tree_last`: these conditions are necessary. A title element that a block instantiates in the first flush runs before one that the mount instantiated after that block, and another tree can run after that of the mount.
- `title_unchanged` ([[ref:svelte-head.title.client-unchanged]]): no run in any operations that give no variable that the text reads another value, whether the effect reads it directly or through a derived.
- `title_nullish`, `titleText_value` ([[ref:svelte-head.title.nullish]]); `unmount_title`, `flush_title_kept`, `destroyed_silent` ([[ref:svelte-head.title.no-reset]]).
- `reach_ok` is the invariant behind them: the lists of child nodes are what the instances say (`Inv`), and the record of each title element is that of the last run of its effect (`RecOk`). `Pkg16SpecialElements06Examples.lean`: the hypotheses are satisfiable.

**Tests.** The generator runs the model for both choices of `memo` and with each effect tree once as the last, and what differs is not asserted: the order in which the effects of two mounts run in one flush, and whether an effect runs when only state and not the text changes. Expected titles are compared after the white space normalization of the getter of `document.title`.

**Simplifications.** The branches of a block that stay are taken out and put back, which gives the same lists as fewer moves. Components read the variables of the page directly instead of through props. There are no transitions, asynchronous expressions, boundaries, or attributes and text that change; expressions have no side effects, so one round of a flush is enough. A hydration is a mount to which the `title` element of the server output is added: that the nodes of the server are reused is [[ref:svelte-head.hydrate]], which is not stated here. The normalization that HTML specifies for the getter of `document.title` is not modelled.

## Library functions in directives {#sec-annex-d-render-pkg-21-stdlib-motion-06}

`SvelteRender/Pkg21StdlibMotion06*.lean` are about the functions of `svelte/transition` and `flip` used by directives ([[ref:sec-transition-directive-use]], [[ref:sec-animate-directive-use]]). The subcommand `library-directives` runs the machine.

### Definitions {#sec-annex-d-render-pkg-21-stdlib-motion-06-defs}

- `St` is the state of the client: the clock, the blocks with their shown and leaving items and the children of the parent in document order, the transition managers of each item, the runs, the two maps of each call of `crossfade`, and the microtask queue. A block is a keyed each block, or an if block as a list with at most one item, whose body is one element.
- `request` is TransitionIn and TransitionOut, `runTransition` and `startRun` are the clauses with these names, `applyAnimation` is ApplyAnimation, `doTask` runs a microtask, `sweep` destroys removed items that wait for no outro, `flush` is a flush and `frame` an animation frame. `Reach` are the states after `mount` and any flushes and frames.
- The configurations are not data: `callDir` calls the function of the directive through the terms of the source of [[ref:sec-annex-d-render-pkg-21-stdlib-motion-03]] and [[ref:sec-annex-d-render-pkg-21-stdlib-motion-05]] with the page as it is at that moment, and a deferred configuration is called by its microtask.
- `parseCss` is ParseTransitionCss, `keyframes` TransitionKeyframes, and `runStyle` the styles that a run applies now. `libDecls` are the declarations of each function by its clause. `Shows` relates a keyframe to the declarations of a CSS text.
- `During` and `Measures` are the states of a flush in which a request is performed and in which an item with `animate:` is measured again; `WhyOk` gives the reasons for which a run is aborted.
- `Follows` says what [[ref:sec-transition-run]] requires of a run in the current state. `Asks` are the transitions that a flush requests, `kept` is the configuration that a manager has kept, and `Uses` says that a request uses `send` or `receive` with a key.

### Theorems {#sec-annex-d-render-pkg-21-stdlib-motion-06-theorems}

- `reach_rest`: the invariant of the reachable states. No task and no entry of the maps of `crossfade` is left after a flush, no run is overdue, and every run has the configuration that its function returned.
- `transition_directive`, `run_origin`, `directive_requested`, `directive_called`, `directive_kept`, `reversed_start`, `fade_element`: [[ref:lib.transition.directive]]. The function is called in the state in which the flush performs the request, and a run that keeps a configuration has that of an earlier run of the same directive.
- `flush_lives`, `frame_lives`, `flush_stops`: a run is aborted only when it has finished, another run of its directive replaces it, its element is destroyed, its deferred configuration did not return a configuration, or a flush updates its item again. `parse_spells` says that ParseTransitionCss reads exactly the declarations of a text whose names and values contain no other `;`.
- `crossfade_pair`, `crossfade_alone`, `crossfade_fresh`: [[ref:lib.transition.crossfade.directive]], for the calls of the two functions in one flush. The proof (`paired`) follows the entries of the maps through the microtasks: an entry stays until the configuration of its counterpart has been computed.
- `flip_directive`, `flip_styles`, `flip_lives`, `flush_order`: [[ref:lib.animate.flip.directive]].

### Simplifications {#sec-annex-d-render-pkg-21-stdlib-motion-06-simplifications}

- Blocks are at the top level of one component, `mount` plays no intros, and the parameters objects do not change. Transitions of nested blocks and the `|global` modifier are not covered here (13-transitions).
- The host answers all questions about the page as a function of the state; the fixed position of a leaving item of an animated block ([[ref:sec-animateeachupdate]]) is part of these answers.
- `tick` functions, transition events and `inert` are not modeled. Numbers are binary64 values, the clock is a rational number, and a duration that is not finite counts as 0.
- The number of keyframes and the interpolation between two of them are parameters. Where several runs set one property of an element, the last requested one wins in `styleOf`; the generated tests leave these cases out.
- That an element is destroyed only after its outros is not stated here: it belongs to [[ref:sec-intros-outros]], and the generated tests compare it.
- The place of leaving nodes among the shown ones and the reuse of the configuration of an aborted `out:` outro are parameters or not stated, because they are implementation-defined.
- The function `fallback` of the user is a function of its arguments and does not read the page.

## Package 05-derived-effects-08: effects in component trees, and deriveds with contexts and bindings {#sec-annex-d-render-pkg-05-derived-effects-08}

The modules `SvelteRender/Pkg05DerivedEffects08*.lean` prove requirements of [[ref:sec-effects-requirements]] on component trees whose scripts create effects and whose templates write to the DOM, and two requirements of [[ref:sec-derived-runtime-client]].

**Definitions.** `Stmt` is the code of an instance script or of an effect function: `$effect`, `$effect.pre`, `$effect.root`, calls of functions and constructors, logs, and writes; `Tm` is a template of expressions, components and `{#if}` blocks. `execS` runs code: a `pre` effect runs at once, a `$effect` of a script is deferred to the end of the initialization. `Node` is the effect tree. A flush (`flushN`) processes rounds (`roundN`): `travN` is TraverseEffectTree, `joinN` puts new content into the document, `userN` is RunUserEffects; an effect is dirty if a dependency has another version than its last run saw, and an effect that has seen a write of the previous round is still scheduled (`mark`, `due`). Each start of a `$effect` function logs the text of the document. `Reach` are the states after `mount` or `hydrate` and any writes, flushes and `unmount`. `renderN` is the rendering of a template without effects, and `RepN` says that an effect tree represents a template. The command `effect-tree` runs `start` and `Op.run`. `Pkg05DerivedEffects08Context.lean` is about the machine of package 15-components-07. `Pkg05DerivedEffects08Binding.lean` adds an element with `bind:value` to the deriveds of Annex D.1 (`BSt`, `BOp`, `sync`; command `derived-binding`).

**Theorems.** `reach_rep`: in every reachable state the effect tree represents the template. `travN_doc`: after a traversal the document is the rendering with the current sources. `pre_init` ([[ref:effect.pre.init]]); `pre_timing` with `deps_read` ([[ref:effect.pre.timing]]); `mount_quiet`, `mount_runs`, `created_runs`, `created_nested` ([[ref:effect.timing.mount]]); `update_dom`, `update_runs` ([[ref:effect.timing.update]]); `order_component`, `script_nested`, `mount_nested` ([[ref:effect.order.component]]); `class_child`, `class_destroyed`, `class_unmount` ([[ref:effect.class]]); `next_round`, `round_pre`, `flush_settles` for the changes that `$effect` functions make during a flush ([[ref:effect.pre.timing]], [[ref:effect.timing.update]]); `derived_start`, `derived_context`, `derived_first_read` ([[ref:derived.component-context]]); `Bind.input_overrides`, `Bind.input_reset`, `Bind.reflects` ([[ref:derived.override.binding]]).

**Simplifications.** Only the functions of `$effect` write sources, and they write no condition of a block; code outside of the tree writes both. The writes of a `$effect.pre` during the traversal ([[ref:reactivity.effect.invalidated-during-traversal]]) are therefore outside of this model, and [[ref:effect.pre.timing]] and [[ref:effect.timing.update]] except those that come after the effect or the DOM update in the traversal; the machine of package 07-reactivity-07 has such writes. An effect root is forgotten when the effect or block that contains it is destroyed or runs again; the tests create roots only in scripts outside of blocks. The order of the updates of one template is the order of the source; the tests do not compare it. The tree has no deriveds, and one tree is mounted. The binding is that of one element and one derived; an effect of the binding that meets an exception of the derived writes nothing.

## Snippet props and the implicit children snippet {#sec-annex-d-render-pkg-10-template-tags-07}

The modules `SvelteRender/Pkg10TemplateTags07*.lean` (package 10-template-tags-07) state which props the content of a component, `svelte:component` or `svelte:self` element gives ([[ref:sec-snippets-children-content]]). They extend [[ref:sec-annex-d-render-pkg-15-components-05]], whose lowering knows only components with a name and rejects `slot` attributes. The subcommand `snippet-props` runs the definitions: `progPC`, `mount`, `update` and `componentSnippetProps`.

**Definitions.** `componentSnippetProps` is [[ref:sec-componentsnippetprops]] as a function on an element, with the two options that decide which white space and comments count. `prepL` rewrites a template to what the lowering knows: `svelte:component` and `svelte:self` become the component that they render (`compName`), an attribute or `bind:` directive with the name of a direct snippet block is removed (`keptItems`), a child for a named slot is removed, a child with `slot="default"` is put in a block that renders only it, and a comment that `preserveComments` keeps becomes a block that renders nothing. `progPC` rewrites and lowers the templates of a program.

**Theorems.**

- `prep_origin`, `origin_of`: every component node of a program, at any depth, comes from a component, `svelte:component` or `svelte:self` element at the same place of a template, with the same preservation of white space. `props_computed`: its snippet props are those of `componentSnippetProps`, in names, order and values.
- `named_prop`, `render_arguments`: [[ref:snippet.props.named]]. `explicit_children`: [[ref:snippet.props.children-explicit]].
- `children_iff`, `implicit_children`: [[ref:snippet.props.children]]. `no_children`, `no_children_default`: [[ref:snippet.props.children-whitespace]]. `children_live`: [[ref:snippet.props.children-reactive]], for a render tag between any other nodes of the child, after the creation and after every update of the parent; `children_live_anywhere` for a render tag in any block, element, snippet or component content of the child.
- `children_attribute`: [[ref:snippet.props.children-attribute]]. `children_override`, `preserved_option`, `preserved_pre`: [[ref:snippet.props.children-override]].
- `dynamic_shadowing`: [[ref:snippet.props.shadowing-dynamic]].

`Pkg10TemplateTags07Examples.lean` has an element for the hypotheses of each theorem.

**Simplifications.** The `this` of `svelte:component` is the name of a component of the program; a value that changes is [[ref:component.dynamic.switch]]. The content for named slots is dropped, not rendered. `svelte:fragment` elements for the default slot and `slot` elements are not lowered. Spread attributes and bindings are not lowered, except a binding that a snippet block replaces; `content_wins` and `snippet_wins` of [[ref:sec-annex-d-render-pkg-15-components-05]] are about them. `let:` directives are not modelled ([[ref:snippet.props.invalid-default]]). The DOM of the model has no comments. A component element with a name and an attribute that shadows a snippet block, an error ([[ref:snippet.props.shadowing]]), gives the props of `svelte:component`.

**Tests.** `tools/lean-packages/10-template-tags-07.js` writes 16 tests, `tests/suite/90-formal-pkg-10-template-tags-07`.

## Binding groups with dynamic members {#sec-annex-d-render-pkg-11-07}

`Pkg11Bindings07.lean` and `Pkg11Bindings07{Machine,Reqs,Command,Examples,Axioms}.lean`; command `bindings-groups`; generator `tools/lean-packages/11-bindings-07.js`.

**Definitions.** `Expr` is a binding expression or the collection expression of an each block, with its key path (`path`) and its identifier references (`refs`). A `Chain` is the list of the scopes of the template around a place, innermost first; a scope is identified by the chain that starts with it, and `resolve` is ResolveBinding ([[ref:sec-resolvebinding]]) in it. `contrib` computes the contributing each blocks of [[ref:sec-bind-group-identity]] from the innermost scope outwards. An `Occ` is a group binding that is set up: its element, component instance, expression, scopes with the item of each each block, group value and bound place. `Occ.key` is the key of its binding group. The machine `St` has the document (the group bindings in document order), the groups with their members and a pending sort, the checked properties and the bound places. `render` changes the document: group bindings that are gone leave their groups, new ones are appended; `micro` sorts the groups that got a member; `toggle` is a click with its `change` event (step 3 of [[ref:sec-bindgroup]]); `flush` runs the binding effects (step 5). `run` is a list of steps.

**Theorems.** All are for every page that a run reaches from an empty one, with any documents.

- `mem_contrib`: `contrib` gives exactly the blocks that the clause defines (`Contributes`). `key_eq_iff`: two keys are equal exactly when the group bindings are in the same binding group as the clause defines it (`SameGroup`).
- `share_iff`, `group_identity`, `group_outside_each`: [[ref:bind.group.identity]]. `per_instance`: [[ref:bind.group.per-instance]]. `each_item`: [[ref:bind.group.each]].
- `group_order`: [[ref:bind.group.order]]. After the microtask that follows the last addition (`pend_micro`), the members are in document order, and the assigned array has the group values of the checked members in document order, the first one of equal ones, if no change of the document after an addition (or from the start) moved members of the group without adding one (`Calm`). Moves before the addition are allowed: an addition always makes a sort due (`pend_render`).
- `no_duplicates`: [[ref:bind.group.no-duplicates]], with any group values: no two elements of the array are the same under SameValueZero, each checked member has its value in it (except the value of the member that was just unchecked), and nothing else is in it.
- `member_removal`: [[ref:bind.group.member-removal]].

**Simplifications.**

- The document after a flush is an input: the generator evaluates the template of the test. The reconciliation of blocks is modelled in other files.
- The item of an each block is its key, or its index without a key. An item of a block that is rendered several times (in the items of an enclosing block that does not contribute) is identified by its key or index only, as the clause does not mention the enclosing block.
- The names of an each block are those of its context and its index. A declaration tag in the body of an each block is a scope of its own.
- Radio buttons are not grouped by the host (they have no `name`). Form reset and hydration of groups are in [[ref:sec-annex-d-render-pkg-11-06]] and [[ref:sec-annex-d-render-pkg-11-05]].
- An expression is modelled as far as the key path needs it; the key path has literal values as the text of their String conversion with their kind (String or other).
- The equality of the executable's values is SameValueZero: the tests give NaN to the model as a value with its own identity, and -0 as 0.
- Moves without an addition leave the order of the members as it is; it is implementation-defined and not tested.

## Direction and reversal of transitions {#sec-annex-d-render-transition-reversal}

`Pkg13Transitions07*.lean` of SvelteRender (package 13-transitions-07) state what happens to the runs of an element when its content is removed or selected again while they are in progress ([[ref:sec-transition-reversal]], [[ref:sec-transitionin]], [[ref:sec-transitionout]]), for the machine of [[ref:sec-annex-d-render-transition-log]]. The subcommand `transition-reversal` adds to the output of `transition-styles` the elements that are in the document after each step.

**Definitions.** `Removing S m` says that the transition `m` is one of TransitionsOf of a unit that is being removed. `Sel val t l iid ms` says that the element `iid` with the transitions `ms` is in content that the values `val` select: every block around it has a unit with the selected key, shown or being removed. `Shn l iid ms` says that the element is in shown content. `OutroFrom` and `IntroFrom` say that a run replaces another one: in every later state, once it has started, the other one is aborted, and the run started from the progress p that the other one had at this time, for the duration of its configuration × |p| or |1 - p|. The invariant `D` says which intro an outro replaces and what can abort an intro, `Kt` that every transition of a unit in removal has an outro that replaces its intro, and that TransitionIn has been performed for every transition whose unit was selected again.

**Theorems.**

- `reach_7`, `flush_7`: the invariants hold in every reachable state, and after a flush for the units that were being removed before it.
- `provides`, `direction`: [[ref:transition.direction]].
- `reversal`: the timing of every run that replaces another one ([[ref:transition.reverse.intro-to-outro]], [[ref:transition.reverse.outro-to-intro]], [[ref:transition.reverse.delay]]).
- `intro_to_outro`: [[ref:transition.reverse.intro-to-outro]].
- `flush_kept`, `outro_to_intro`, `shown_stays`: [[ref:transition.reverse.outro-to-intro]].
- `reverse_delay`: [[ref:transition.reverse.delay]].
- `flush_go`, `frame_go`: a flush and an animation frame leave every run that plays in the same playback until its end is due (`flush_plays`, `frame_plays`), and a flush requests an intro only for the transitions of units that were being removed and of new elements, a frame for none.
- `delay_keeps`: [[ref:transition.reverse.delay]], also for the flushes during the delay.
- `in_continues`, `out_leaves_in`, `in_untouched`, `in_frames`: [[ref:transition.inout.continue]].
- `inout_restart`, `in_one`: [[ref:transition.inout.restart]].
- `aborted_silent`: an aborted run does nothing more. `stop_held`: the runs that a manager holds are aborted when its element is destroyed. All runs of the manager are treated in [[ref:sec-annex-d-render-transition-stop]].

`Pkg13Transitions07Examples.lean` satisfies the hypotheses with states that the kernel computes, for an element with `transition:` and one with `in:` and `out:`.

**Simplifications.** Those of [[ref:sec-annex-d-render-transition-log]]. The theorems about a flush are for flushes in which no transition function throws. The elements of `svelte:element` are not in `Sel`, since the machine does not update them. The tests do not compare the styles of an element with two directives, nor those of runs with an easing function (the tests of `transition-styles` do).

## Attachments: ApplyAttachment (package 14-element-directives-07) {#sec-annex-d-render-pkg-14-element-directives-07}

`SvelteRender/Pkg14ElementDirectives07*.lean`, subcommand `apply-attachment`, generated tests `90-formal-pkg-14-element-directives-07`.

**Definitions.**

| Lean | Specification |
|---|---|
| `evalTag` | the function of the `block` effect, step 3 of [[ref:sec-applyattachment]] |
| `runTag`, `callClean` | a run of the `user` effect of step 3.e.i: RunTeardown ([[ref:sec-runteardown]]), the call, the new teardown ([[ref:sec-runeffect]]) |
| `tearTag`, `tearAll`, `remove` | the destruction of the effects, after the element has left the document |
| `fail` | InvokeErrorBoundary; a run of the `block` effect whose cleanup threw ends there, since the boundary has destroyed the effect (step 3.d of [[ref:sec-applyattachment]]) |
| `Page`, `Op`, `step`, `run` | the host element with its attributes, content (`mount`, `update` of the subcommand `render`) and attach tags, in a block and optionally an error boundary; changes, removal, unmount |
| `Act`, `Deps`, `notifies`, `runWrites` | the page driven by assignments to variables of a component in runes mode or legacy mode (`IsStrictlyEqual`, SafeEquals) |

All are generic in the oracle for ECMAScript; `attachOracle` is the one of the subcommand, and `attachLaws` proves the laws (`Laws`) that some theorems assume.

**Theorems.**

- `attach_call`, `attach_call_all`, `host_dom`, `attach_call_throws`, `fail_spec` ([[ref:attach.call]]).
- `attach_cleanup`, `attach_cleanup_destroy`, `attach_result`, `attach_cleanup_throws`, `attach_cleanup_throws_boundary`, `attach_cleanup_throws_destroy`, `attach_cleanup_remove` ([[ref:attach.cleanup]]); `attach_return_ignored` ([[ref:attach.return.ignored]]).
- `attach_falsy`, `attach_falsy_no_error`, `attach_falsy_mount`, `attach_falsy_change` ([[ref:attach.falsy]]); `attach_not_callable`, `attach_not_callable_mount`, `attach_not_callable_change` ([[ref:attach.not-callable]]); `attach_same` ([[ref:attach.same]]); `attach_to_falsy` ([[ref:attach.to-falsy]]).
- `run_at` (a property that the runs of the effects of one tag keep holds in the whole life of the page), `attach_multiple`, and `attach_independent`, which holds for every oracle ([[ref:attach.multiple]]).
- `attach_legacy`, `attach_legacy_change`, `legacy_notifies`, `attach_modes` ([[ref:attach.legacy]]).
- `attach_change_exact`: what a flush without an exception adds to the events of one tag, for a new, the same and a falsy value.

**Simplifications.**

- Which effects a change runs again is an input of `run`. `runWrites` computes it from the variables that the expression and the attachment read (`Deps`), each of which is reactive; in a component in legacy mode that needs a reference in the template.
- The host is a regular element without `use:` directives, transitions and spread attributes; the removal is immediate.
- The document state (`dom`) of an evaluation or a cleanup during a change is that after the template effects, whose order relative to the `block` effects is implementation-defined; the subcommand shows it only for the calls of attachments.
- `attach_multiple` assumes that no exception is thrown and that the heap of the oracle has one value.
- In the oracle of the subcommand, objects and functions with the same content are the same value, and there is no NaN. The theorems do not depend on it.

## Lifecycle callbacks and the state of instances {#sec-annex-d-render-pkg-15-components-08}

The modules `SvelteRender/Pkg15Components08*.lean` (package 15-components-08) start from the statements of the scripts: which callbacks they register ([[ref:sec-lifecycle]]), when these run, what they find in the document, and which state they read. The subcommand `lifecycle-run` executes the events of a page (`stepW`) and prints the log and the document after each.

**Definitions.**

- A component has a script with `$state` declarations, props, code that runs at once, `onMount`, `onDestroy` and `$effect` calls, and a template with component elements, elements with actions and attachments, and `if` blocks on the state of the instance, nested in any way. The callbacks read, assign and increment the variables of their instance, and return undefined, a number, a promise or a function.
- The state (`St`) has the document, the created nodes (the marker of each instance, and each element), the sources, the fields of the user effects ([[ref:sec-reactivity-effect-records]]) and the log. The tree (`Eff`, `Sub`) has the user effects and the blocks with their branches, of which some may be offscreen or play an outro.
- `instE` is InstantiateComponent ([[ref:sec-instantiatecomponent]]) and InstantiateFragment, `runUser` is RunEffect ([[ref:sec-runeffect]]), `passE` is UpdateBranchSlot ([[ref:sec-updatebranchslot]]) in a traversal, in the eager re-run after a user effect ([[ref:sec-runeagerblocks]]), or at the end of the outros, `destroy` is DestroyEffect ([[ref:sec-destroyeffect]]), and `round` is one batch of a flush ([[ref:sec-processbatch]]).
- `Reach` are the pages that a sequence of events reaches: `mount`, `unmount` with or without `outro`, an event handler of an instance, a flush, and the end of the outros. `want` is the callback that a statement or directive registers; `runs` and `cleans` count its calls and those of its teardown in the log; `hist` are the values that the code of an instance has given to a variable. The log records with each call what it finds in the document: a callback, whether all nodes of its instance are there (`St.whole`: the marker and the elements in no block), and a teardown, whether any of them still is (`St.partly`, also those in blocks).

**Theorems.**

- `World.Ok` with `reach_ok`: in every page, each callback that a statement or directive of a node in the tree registers has its user effect in the tree, the document has exactly the nodes of the inserted branches, and the counts in the log fit the fields of the effects. `fitSL`: the elements of an instance that are in no block are in the same branch as its marker, and the others are below this branch.
- `onMount_runs`, `callback_in_document`, `nodes_together`: [[ref:lifecycle.onmount.timing]]. `mount_defers`, `mount_flush_runs`, `only_flush_runs`: [[ref:component.mount.effects-deferred]].
- `onMount_once`, `onMount_stays`, `never_called`, `destroyed_before_flush`: [[ref:lifecycle.onmount.untracked]]. `onMount_cleanup`: [[ref:lifecycle.onmount.cleanup]]. `onDestroy_once`, `cleans_eq`, `not_run_not_cleaned`, with `never_called` and `destroyed_before_flush`: [[ref:lifecycle.ondestroy]].
- `called_after_removal`, `destroy_order`: [[ref:lifecycle.ondestroy.after-removal]].
- `own_state`, `own_reads`, `own_sources`, `writes_own`, `reruns_own`, `own_effects`: [[ref:component.instance.independent]].

**Simplifications.**

- A callback is a list of reads, assignments and increments; it calls no `flushSync`, `mount` or `unmount` and does not throw. Teardowns only log. A theorem about a flush is about one that ends; otherwise the flush throws `effect_update_depth_exceeded` ([[ref:batch.depth-limit]]) and the model gives no page.
- The only blocks are `if` blocks on one variable. Props are constants, and there are no deriveds, `$effect.pre` callbacks or context functions; the last are in [[ref:sec-annex-d-render-pkg-15-components-07]].
- An instance has a marker at the start of its content; the theorems that say that an instance is in the document mean this marker. The nodes of a child component are those of the child instance (`destroy_order` has them all). All outros that play end at the same time.
- When the user effects of one batch invalidate several blocks, the model re-runs the blocks and performs the commit actions of the next batch in tree order, while [[ref:sec-runeagerblocks]] re-runs them in the order in which the writes mark them, and [[ref:sec-processbatch]] performs the actions in the order in which they were recorded. This changes the order of the events of different blocks, about which the theorems of this section say nothing; the generated tests avoid it. When a user effect selects a branch again that plays its outro, the model runs the invalidated user effects of the branch in the batch that resumes it.
- The model has no hydration; the generated tests call `mount`.

## Texts, comments and regular elements {#sec-annex-d-render-markup}

`SvelteRender/Pkg02Markup08*.lean`, `SvelteElements/Pkg02Markup08Destroy.lean` and `SvelteSSR/Pkg02Markup08.lean` prove the requirements of [[ref:sec-text]], [[ref:sec-comments]], [[ref:sec-expression-tag-runtime]] and [[ref:sec-instantiateregularelement]] on `mount`, `update` and `ssrTree`. `svelte-model render-markup` prints the DOM node by node, with identities and text writes; `ssr-markup` prints the server output without hydration markers; `text-effects` runs the effects of text runs in the reactivity machine.

**Definitions.** `lowerFragX` is the lowering of the unified model with the compile option `preserveComments`, `noscript`, nested `script` elements, a static `is` attribute, tag names with upper-case letters and spread attributes that are object literals. The core language and the machine are unchanged: a comment and an `is` value are written in the tag of a core element, in a form that no tag name has (`decTag` reads them back, `dec_tag` and `dec_comment`). `domL` reads the DOM of an instance: `Text`, `Comment` and element nodes with their `is` value, children and template contents. `Pieces` says that a list of DOM nodes is, in source order, the DOM of each run and each node of a cleaned fragment, all in one given scope: that of the mount or of the last update. `runRd` is the function of the effect of a text run. `Raises` and `URaises` say that an instantiation or an update reaches an expression that throws. `Destroys` says which fragment instances an update destroys.

**Theorems.**

- `mount_order` and `update_order` ([[ref:markup.fragment.order]]), `text_node` ([[ref:text.runtime.node]]), `comments_kept` and `comment_node` ([[ref:markup.comment.preserved]]).
- `comments_removed`, `comments_first` and `server_comments` ([[ref:markup.comment.removed]]).
- `run_string`, `stringify_value`, `run_nullish`, `run_is_text` and `run_no_tag` ([[ref:markup.expression-tag.stringify]], [[ref:markup.expression-tag.nullish]], [[ref:markup.expression-tag.no-html]]).
- `run_again`, `run_effect`, `run_dependency_change`, `text_update` and `text_written` ([[ref:markup.expression-tag.update]]); `runRd_static` and `run_static` ([[ref:markup.expression-tag.static]]).
- `raises_mount`, `raises_update`, `boundary_mount`, `boundary_update` and `boundary_failed_update` ([[ref:markup.expression-tag.throws]]).
- `element_create`, `local_name`, `element_noscript`, `element_is`, `element_script` and `element_template` ([[ref:markup.element.create]], [[ref:markup.element.lowercase]], [[ref:markup.element.noscript]], [[ref:markup.element.is-static]], [[ref:markup.element.script]], [[ref:html.template.content]]).
- `command_following` and `void_start_tag` ([[ref:markup.void.command]]).
- `destroyed_removed` and `unmount_removes` ([[ref:markup.element.destroy]]). `destroyed_removed` assumes that SameValueZero is symmetric and transitive.

**Simplifications.** The lowering rejects special elements other than `svelte:element` and `svelte:boundary`, declaration tags, a conditional callee of a render tag, spread attributes that are not object literals, and server output with `preserveComments`. The names of MathML and SVG elements that the specification leaves to the implementation are kept as written. `Destroys` does not cover a `failed` snippet that is instantiated again with an exception equal to the one before. The effect of a run and the update of its `Text` node are two models joined by the String of the run: the reactivity graph is not built from the template.

## The await block machine {#sec-annex-d-render-pkg-09-control-flow-09}

`SvelteRender/Pkg09ControlFlow09.lean` is a machine of one await block, CreateAwaitBlock ([[ref:sec-createawaitblock]]) with its callbacks, tasks, flushes and destruction, in a component that contains it at any depth in elements, first branches of if blocks and boundaries. The content of the clauses is created and updated by `mount` and `update`. `Pkg09ControlFlow09Inv.lean` and `Pkg09ControlFlow09Steps.lean` prove the invariants, `Pkg09ControlFlow09Reqs.lean`, `Pkg09ControlFlow09Sync.lean` and `Pkg09ControlFlow09Runs.lean` the requirements, and `Pkg09ControlFlow09Place.lean` connects the machine with the template of the source and with `render`. `SvelteSSR/Pkg09ControlFlow09Hydrate.lean` has the hydration of the pending fragment. `Pkg09ControlFlow09Axioms.lean` audits every theorem, `Pkg09ControlFlow09Examples.lean` has build-time checks and examples that satisfy the hypotheses (both in the two libraries).

### Definitions {#sec-annex-d-render-pkg-09-control-flow-09-defs}

- `Thens`: what the property `then` of a value is (reading it can throw), whether it is callable, what the method does while it is called (`Act`: calls of the callbacks, an exception), and the identity of a promise. `isThenable` is IsThenable.
- `Block`, `Frame`, `Sys`: the block, one construct around it, and the component. `plug` puts the block into the constructs, and `locate` finds it in a lowered template.
- `St`: the state of the component and the one that the DOM shows, the status of the block effect (`live`, `failed` in a boundary, `off` in an if block, `gone`), the latest run, the settled runs, the branch slot, the microtasks, the settled promises, and the log. `Ev`: an evaluation of the expression, a call of `then`, the creation of the content of a clause, an error that a boundary takes, and an exception that leaves the runtime.
- `runBlock`, `runThenable`, `settle`, `doCheck`, `flush`, `reportAt`: step 8 of CreateAwaitBlock, onFulfilled and onRejected, the task of step 8.c.vi, Flush, and the report of an error to the nearest boundary with a `failed` snippet.
- `Op`, `step`, `start`, `Reachable`: a write, a flush, a call of a callback of a run, the settlement of a promise, a microtask and unmount; the state after `mount` or hydration; the states that any schedule reaches.
- `clauseDoc`: the DOM that `render` gives for the clause of a state; `Shows`: the block lives and shows a state, in the DOM of the component. `Clean`: no exception has left the runtime since the latest evaluation of the expression. `Calm`: no boundary inside a clause has failed.

### Theorems {#sec-annex-d-render-pkg-09-control-flow-09-theorems}

- `thenable_iff`, `then_called_once`, `runs_distinct` ([[ref:await.thenable]]).
- `start_shows`, `flush_reruns_shows` ([[ref:await.non-thenable]], [[ref:await.sync-settle]]): the clause is shown when `mount`, `hydrate` or the flush returns, and no other clause has been created. `sync_never_pending` ([[ref:await.sync-settle]]): no schedule creates the pending fragment for a run that settled within `then`.
- `flush_creates_shows`, `flush_tasks_shows`: the same when a flush creates the block, and when the task of an earlier run still waits.
- `pending`, `pending_after_flush` ([[ref:await.pending]]).
- `fulfilled` ([[ref:await.fulfilled]]), `rejected` ([[ref:await.rejected]]): the clause is in the DOM when the callback returns. `reaction_shows`: the same for the microtask of a promise. `settled_throws`: an exception of the clause is an error of the block.
- `rejected_without_catch`, `rejected_reported`, `rejected_uncaught`, `reaction_rejects` ([[ref:await.rejected-without-catch]]); within `then`: `start_rejects`, `flush_rejects`, `flush_creates_rejects`, and without a boundary `start_rejects_uncaught`, `flush_rejects_uncaught`.
- `destroyed_ignored`, `destroyed_by_unmount`, `destroyed_by_if` ([[ref:await.destroyed]]), `earlier_ignored` ([[ref:await.latest]]), `reaction_ignored`: the settlement of a run that is not the current one is the identity, after any further schedule.
- `missing_shows`, `missing_pending`, `missing_then`, `lower_absent` ([[ref:await.missing-clauses]]).
- `hydrate_start`: hydration ends in the state of a mount and a flush. `SvelteSSR.Pkg09ControlFlow09.hydrate_pending`, `hydrate_continues` ([[ref:await.hydrate.pending]]): the server output of the block is adopted without a created node, and every later step is that of the client.
- `locate_plug`, `dom_render`: the DOM of the machine is `render` of the whole template when the oracle gives the state that the block shows. `calm_of_plain`: `Calm` holds for clauses without boundaries, components, render tags and each blocks.

### The command `await-block` and generated tests {#sec-annex-d-render-pkg-09-control-flow-09-tests}

`svelte-model await-block` runs the machine for a template, its thenables and a schedule, and gives the DOM and the events after each step. `tools/lean-packages/09-control-flow-09.js` writes `tests/suite/90-formal-pkg-09-control-flow-09` (23 tests, 3 of them pseudorandom). The components record the evaluations of the expression, the calls of `then` with the receiver, the creations of the clauses and the errors of the boundaries. `defect-sync-stuck`, `defect-sync-same-clause` and `defect-sync-uncaught` are expected failures of the reference ([[ref:sec-annex-f-await-sync-batch]]); the others pass.

### Simplifications {#sec-annex-d-render-pkg-09-control-flow-09-simplifications}

- One await block for each machine. Each blocks, key blocks, components and later branches around the block are not constructs of the machine; `destroyed_ignored` holds for a destroyed block whatever destroyed it. The command finds it in elements, first branches of if blocks and boundaries; an await block inside a clause is one of the oracle (`RCtx.awaitState`), and the command accepts only clauses without boundaries, components, render tags and each blocks.
- A write gives the new state of the component as an argument, with whether a value that the expression read has changed; the machine does not track dependencies. The callbacks and `then` do not write to the state.
- The test of an if block that throws counts as false, and an exception of the constructs around the block is not one of the machine. Boundaries have no `onerror` and no reset.
- The content of a clause follows a second call of a callback within `then` at once, not at the end of the flush. The order in which the tasks that wait run before or after the invalidated effects of a flush is fixed (tasks first); Annex E leaves it open, and no generated test depends on it.
- Forks, asynchronous batches, transitions and hydration mismatches are not modelled. The hydration over the server output of a thenable that settles within `then` is covered by the state (`start_shows`), not by the claims of the nodes.

## Snippets as values {#sec-annex-d-render-pkg-10-template-tags-08}

The modules `SvelteRender/Pkg10TemplateTags08*.lean` (package 10-template-tags-08) state what a flush does when the callee of a render tag changes or the tag is removed, and what JavaScript code can do with a snippet. They use the machine of [[ref:sec-annex-d-render-pkg-10-template-tags-06]]. The subcommand `snippet-values` runs the definitions on the abstract syntax of several components.

**Definitions.**

- `Step`, `sub`: a place in an instance: a node of a fragment, the content of an element, or a fragment that a slot shows under a key. `tmpl` is the fragment of the template at a place.
- `Same`, `Gone`: an instance is the same after a flush (scope, state cells, DOM nodes, effects); or it was destroyed: nothing of it is left, and what its effects did are their teardowns.
- `fnOf`, `typeOf`, `callFn`, `str`, `prim`: the values with a [[Call]] method, `typeof`, calls with the check of the arguments, and the conversions to a string and to a primitive value, which throw for a snippet in development mode. `evalS` evaluates the expressions of the tiny language with them.
- `renderNd`: a render tag whose callee is such an expression; `checkCallee` is step 3.b of [[ref:sec-renderrendertag]] for a value that is no snippet.
- `parseTag`, `chains`: the callee and the arguments of a render tag, whether it is optional, and the short circuit of optional chains, which is made explicit as a conditional expression.
- `Static.nonReactive`: the non-reactive bindings of [[ref:render.nullish]]. For legacy mode, `Static.legacyState` is IsLegacyState ([[ref:sec-islegacystate]]) on the scopes and references of the static model.
- `Comp`: a component is a snippet whose parameters are the names that `$props()` binds and whose body is the declarations of the script and the template. `propOf` is what the content of a component element gives, `exportsOf` the instance exports, and `settle` the assignments of `bind:this`.

**Theorems.**

- `update_places`, `flush_places`: for every place, what was there before and after a flush is the same instance, or was destroyed, or is new.
- `callee_change` ([[ref:render.callee-change]]), `optional_initial`, `optional_change`, `optional_callee`, `optional_tag`, `short_circuit`, `optional_link` ([[ref:render.optional]]).
- `nullish_throws`, `nullish_never`, `Static.nonReactiveCallee_iff`, `Static.answer_iff`, `Static.reactive_callees` ([[ref:render.nullish]]).
- `tag_removed`, `gone_forever`, `if_hidden`, `item_removed`, `unmounted` ([[ref:snippet.destroy]]).
- `typeof_snippet`, `typeof_function` ([[ref:snippet.value.function]]); `snippet_identity`, `snippet_identity_once`, `same_instance`, `snippet_equal` ([[ref:snippet.value.identity]]); `direct_call`, `direct_call_cases`, `tagArgs_accepted` ([[ref:snippet.value.direct-call]]); `stringify`, `stringify_array` ([[ref:snippet.value.stringify]]).
- `export_value`, `export_rendered`, `settled_this`, `Static.instance_export_accepted` ([[ref:snippet.export.instance]]).
- `let_children`, `let_children_read`, `invalid_default` ([[ref:snippet.props.invalid-default]]).
- `initial_ok`, `settle_reach`, `body_nodes`: what the executable runs satisfies the hypotheses of the theorems, and the blocks and tags of the source text are the nodes that the theorems are about.

**Simplifications.** The theorems about flushes are about runs that complete. What the specification leaves to the implementation is an exception with a mark (`implDefined`), about which the theorems say nothing. The properties of functions are not in the model. A chain that continues after a chain in parentheses, as in `(a?.b).c`, and an optional call that is not the last one of a render tag are refused. `settle` assigns the instance exports after the flush and flushes again, and the instance exports are an object with the values at that time. The declarations of the instance script are evaluated in order, before the template; variables without a rune are held in cells, but the generated programs assign only reactive ones. `let:` directives on `svelte:fragment`, the default slot, and module scripts are not translated.

Generated tests: `tests/suite/90-formal-pkg-10-template-tags-08` (`tools/lean-packages/10-template-tags-08.js`).

## bind:this on a page {#sec-annex-d-render-pkg-11-08}

`Pkg11Bindings08.lean` and `Pkg11Bindings08{Upd,Shape,State,Destroy,Run,Reqs,Command,Examples,Axioms}.lean`; command `bind-this`; generator `tools/lean-packages/11-bindings-08.js`.

**Definitions.** `Acc` are the accessors of a binding ([[ref:sec-bindingaccessors]]): any two Lean functions of a view of the state and of the values of the each parts. `chainAcc` gives those of a member chain, with optional reads and an ordinary assignment. `Tm` is a template of elements with `bind:this`, components with a script and effects, blocks with one branch or none (`{#if}`, `{#key}`, `svelte:element`) and each blocks; `Live` is the effect tree with the BindThis effects ([[ref:sec-bindthis]]), each with its target, the component that contains the directive (which may be further out than the component around it, for snippet content) and the values of its parts. `create` and `update` compute the new content and the operations of a flush: `now` in the traversal (scripts, `$effect.pre`, creation, then destruction), `mid` in the traversal that follows because each blocks changed the variables of their items (runs of the render effect of BindThis), and `later` as user effects (first runs of BindThis, `$effect`). `destroyF` and `destroyTop` are DestroyEffect with step 2.b of BindThis: the null waits for the teardown of an ancestor. `exec` performs an operation on the current values and the teardown view. `mount`, `Page.step` and `Page.unmount` are the runs that the command executes.

**Theorems.** Except where stated they are for all templates, lists and accessors. `Run` are the pages that a run reaches, without an assumption about the accessors or the program. `Reach` are those that it reaches when no two live elements are bound to one place and the program assigns neither the bound places nor the objects on the way to them; `chain_plain` shows that member chains satisfy the assumption on the accessors (`Plan`).

- `create_upd`, `update_upd`: the operations of a flush treat each BindThis as BindThis says, and nothing else: a teardown, once, if its content is gone; a run if its parts changed; a first run if it is new.
- `place_holds`, `retag`: [[ref:bind.this.element]]. `place_holds`, `left_null`, `flush_elements`, with `create_shape` and `update_shape` (`Sync`: the parts are the values of the variables of the item): [[ref:bind.this.each]].
- `rerun_same_place`: when the parts change and denote the same place, the place holds the element afterwards, also when the program has assigned another value to it. svelte 5.59.2 assigns null there (`90-formal-pkg-11-bindings-08/each-same-place`, [[ref:sec-annex-f-bind-this-same-place]]).
- `script_reads_initial`, `script_reads_no_new`, `script_reads_start`, `effect_after_init`, `effect_sees_element`: [[ref:bind.this.timing]].
- `setter_calls`, `setter_ops`: [[ref:bind.this.function]], without any assumption about the page.
- `nullish_object`: [[ref:bind.this.nullish-object]]. `nullish_assign_throws`: the assignment of the element throws when the object is nullish.
- `null_timing` (`update_placed`, `destroyTop_under`, `destroyF_teardowns`), with `Gone` for the outermost destroyed branch effects, `flush_nullLast`, `teardown_sees_element`, and `null_order` for several nulls in one teardown: [[ref:bind.this.destroy-timing]].

**Simplifications.** A variable is a property of an object that is never nullish. Values are nullish values, bound elements and instances, state proxies of them, objects of the program and numbers. Getters have no side effects and do not throw; after an assignment that throws the model says nothing more. The values and lists of the blocks do not depend on the variables of each blocks or on the bound places. There are no outros (for these see `bind_this_outro`, [[ref:sec-annex-d-render]]), no `{:else}`, no async content and no boundaries. The first runs in one flush are given in tree order; the order in which the reference runs those of new items among those of new content in kept items was not compared. The nulls that one effect performs are assigned in the opposite order of the creation of the directives.

## Which intros play {#sec-annex-d-render-transition-intros}

`Pkg13Transitions08*.lean` of SvelteRender (package 13-transitions-08) state which intros play ([[ref:sec-intros]], [[ref:sec-transition-intro-option]], [[ref:sec-transition-svelte-element]]), for the machine that the subcommand `transition-intros` runs.

**Definitions.** `T` is a template of elements with transition directives and of constructs (`Kind`) on a variable: the scoping blocks `#if`, `#key`, `#await` and `#each`; the render tag, the dynamic component and `<svelte:element>`, which are removable units but no scoping blocks; `later`, content that waits for a promise; and `wait`, around a construct whose expression needs the value of a promise, which is created when the promise has settled, with the value that IntrosEnabled had when the `wait` was created. `Kind.wants` gives the keys of the units that a construct shows for the value of its variable. `St` has the variables, IntrosEnabled, the scoping blocks that have completed their first run and the history: the creation of an element with IntrosEnabled at that time, the end of the first run of a block, the insertion of an element, the start of an intro and of an outro, and the destruction. `inst` instantiates a template and `waits` is MaybeScheduleIntro, with the decision `MotionU.schedulesIntro` of [[ref:sec-annex-d-render-motion-units]]; `playEvs` starts the scheduled intros when the content gets into the document; `upd` is a flush, `tOf` TransitionsOf, `endL` the end of outros. `Reach` are the states after `mount` or `hydrate` and any flushes and ends of outros. `At` says that a construct is at a place of the content whose surrounding units are shown, and `Place` that it is at the same place after an operation.

**Theorems.** The invariant `WInv` holds in every reachable state (`Reach.inv`): the history of an element that is in the document has its creation, its insertion and then exactly the intros of the decision at its creation, and that of an element that waits has none. From it follow `intro_plays`, `intro_global` and `intro_local`. `mount_option` and `hydrate_option` are about the initial render, `after_mount` about the content that a flush creates, `intro_async` and `async_settled` about content that is shown when a promise has settled. `async_initial` is about the whole initial render while promises settle (`Settle`), with the content of `wait`; `wait_mark` and `wait_settled` are about one `wait`, after any operations. `unit_added` and `unit_removed` give the events of a flush for a unit at any place of the content; `intro_transparent`, `svelte_element_replace`, `svelte_element_hide` and `svelte_element_show` are the cases of the constructs that are not scoping blocks, `svelte_element_replace_resume` that of a new tag name whose element is still being removed, `outs_iff` the outros that a removal waits for, and `leaving_stays` and `leaving_ends` the time until the outros have ended. `Pkg13Transitions08Examples.lean` has instances of the hypotheses.

**Simplifications.** Time is abstract: an operation ends any set of outros; the runs are those of the sections above. The items that an each block removes together are destroyed one by one and not as an outro group. No effect writes state, and no content is destroyed before its effects have run. Deferred configurations and `inert` are not modeled. A promise is a variable that becomes truthy once; the value that a `wait` block then uses is another variable. The reference creates the content of a `wait` block with IntrosEnabled true ([[ref:sec-annex-f-intro-async-block]]). In hydration the elements count as inserted at the end of `hydrate`, although the server rendered them. Content that is not in the document plays no outros when it is removed. The pending content of an await block is created in the first run of the block, and nested calls of `mount` are left out (both implementation-defined, Annex E). An `{:else if}` is a clause of its if block. The order of the intros that one operation starts is implementation-defined; the tests compare them sorted.

## Attachments: attachment keys and components (package 14-element-directives-08) {#sec-annex-d-render-pkg-14-element-directives-08}

`SvelteRender/Pkg14ElementDirectives08*.lean`, subcommand `component-attachments`, generated tests `90-formal-pkg-14-element-directives-08`.

**Definitions.**

| Lean | Specification |
|---|---|
| `Tmpl`, `Comp`, `Host`, `number` | component tags and elements with attributes, spread attributes and attach tags; each attach tag gets a number, from which the instance makes its attachment key |
| `compObj`, `propsOf`, `viewOf` | the props object of an instance, a rest props object ([[ref:sec-props-rest]]), `$$props` and `$$restProps` ([[ref:sec-legacy-dollar-props]]), with String and Symbol keys |
| `hostObj` | the merged object of an element |
| `planHost`, `refresh`, `isNew`, `gone` | ApplySpreadAttachments ([[ref:sec-applyspreadattachments]]): which attachments are destroyed and applied |
| `runKid`, `callPV` | a run of the user effect of ApplyAttachment ([[ref:sec-applyattachment]]) for a value under a key |
| `World.lazy`, `PV` | the two forms of the value under the key: the value of the expression, or a function that evaluates it (Annex E) |
| `Page`, `Act`, `step`, `run` | the page in a block and optionally an error boundary; assignments, removal, unmount, another component under a dynamic component tag |

All are generic in the oracle for ECMAScript; `compOracle` is the one of the subcommand, and `compLaws`, `compRefl` and `world_old` prove the laws that some theorems assume. The subcommand computes both forms of the value; the generator fails if the results differ.

**Theorems.**

- `inv_run`, `steady_run`: the invariants that the theorems about a flush assume hold on the pages of `run`.
- `key_mount`, `kid_runs_as_tag`, `key_no_attribute` ([[ref:attach.key]]); `key_update_same`, `key_update_other`, `key_update_falsy`, `key_update_throws` ([[ref:attach.key.update]]).
- `key_spread`, `spread_merged`: the properties of the spread objects are those of the merged object that these theorems are about; `calls_shown`: attachments are called only while their element is in the document ([[ref:attach.key]]). `key_update_same_any`, `key_update_throws_flush`: flushes that throw ([[ref:attach.key.update]]).
- `receives_iff`: which elements receive the property of an attach tag, as the inductive definition `Has`; `wrap_runs_as_tag`: the second form of the value ([[ref:attach.component.spread]]); `component_never`: nothing under the key of a tag that no element receives ([[ref:attach.component.unused]]).
- `component_prop`, `component_keys_instance`, `keys_run` ([[ref:attach.component.prop]]); `component_spread`, `component_swap`, `component_destroy` ([[ref:attach.component.spread]]); `component_update` ([[ref:attach.component.update]]); `component_stable`, `component_stable_many`, `component_stable_throws` ([[ref:attach.component.stable]]); `component_unused`, `no_spread` ([[ref:attach.component.unused]]).

**Simplifications.**

- All expressions are evaluated in one scope, the variables of the page; the content of a component is a list of elements and component tags, without blocks of its own.
- Spread values are snapshots of own properties, without getters.
- The order in which expressions are evaluated, and the order between different attachments of a flush, are not claimed; the tests compare the calls for each element and attachment.
- `component_update` says nothing about a value that is strictly equal to the previous one (Annex E).
- A program that takes an attachment key of an attach tag out of a props object and puts it in another object is excluded (`OldKeys`), as are assignments to `$$props`.
- After an exception that leaves a new dynamic component half created, the page has no elements.
- In the oracle of the subcommand, objects and functions with the same content are the same value, except for function expressions, which give a new value at each evaluation.

## Roots, targets and exports objects {#sec-annex-d-render-pkg-15-components-09}

The modules `SvelteRender/Pkg15Components09*.lean` (package 15-components-09) put the instances of [[ref:sec-annex-d-render-pkg-15-components-08]] into a page: targets with nodes of the page and of several roots, the calls of `mount`, `hydrate` and `unmount` ([[ref:sec-mount-functions]]), and the instance exports objects ([[ref:sec-component-instance-exports]]). The subcommand `mount-run` executes the events of a page (`step`) and prints the child nodes of the targets, the log and the promises after each.

**Definitions.**

- A node (`Nd`) is a node of the page, a node of an instance or element of a root, an anchor of a block, or the empty Text node that `mount` appends when no `anchor` is given. A page (`Page`) has the child nodes of each target, the roots, the heap of the exports objects and objects of the page, the values that `mount` and `hydrate` returned, the mounted roots, the promises and the log. The state of a root is a page of package 15-components-08.
- `Root.lay` is the content of a root with its anchors. `Page.commit` applies the difference between the old and the new content of each root to its target: it removes nodes, and inserts each new node before the next one that is there.
- `Page.start` is Mount ([[ref:sec-mount]]), `Page.unmount` is Unmount ([[ref:sec-unmount]]), and `Page.hit` looks up its argument among the mounted roots. `Page.call` uses an export, and `Page.flush` and `Page.finish` run a flush and the end of the outros.
- `run` executes a list of events. `isMounted k es` says of the list only that it mounts the root `k` and does not unmount it later. `NewContent` is the content of a new root, and `TornDown` says which teardowns a destruction calls.

**Theorems.** `reached` proves the invariants (`Core`, `Mtd`) for every page that a list of events reaches: the nodes of a root in its target are those of its tree, once each, and the lookup of `unmount` agrees with `isMounted` (`hit_iff`).

- `mount_target`, `mount_content`, `shown_doc`: [[ref:component.mount.target]]. `mount_anchor`: [[ref:component.mount.anchor]]. `mount_possible`: every such call gives a page.
- `mount_returns`, `hydrate_returns`, `returned_stays`, `call_acts`: [[ref:component.mount.returns]]. `exports_object`, `exports_distinct`, `object_stays`: [[ref:component.instance.exports-object]].
- `unmount_destroys`, `unmount_onDestroy`, `unmount_tears`: [[ref:component.unmount]]. `no_residue`, `unmount_no_residue`, `gone_clean`: [[ref:component.unmount.no-residue]].
- `unmount_promise`, `unmount_returns`, `unmount_pending`: [[ref:component.unmount.promise]]. `unmount_not_mounted`, `unmount_no_warning`: [[ref:component.unmount.not-mounted]].

**Simplifications.**

- Those of [[ref:sec-annex-d-render-pkg-15-components-08]]. An element has no children, so the content of a root is a list of siblings.
- The exports of a component are constants and functions, given for each place of the template; no test can tell the object that `mount` returns from a copy with the same constants and functions. The exports objects of the instances are created together at the end of the step that creates the instances; no code of the model can look at them earlier.
- The page inserts and removes only its own nodes, and it does so between calls. The changes of a flush are applied to the targets at its end, and the flush visits the roots in the order of their creation; the generated tests compare the log of each root for itself.
- `hydrate` is called on a target with the server output of the component, which the model has as one node; mismatches are in [[ref:sec-hydration-mismatch]]. That `unmount` keeps nodes of others which stand between the nodes of the root is a choice of the model ([[ref:component.unmount]] leaves it to the implementation). `no_residue` is about roots of `mount`, `gone_clean` also about those of `hydrate`.
- An event that the page cannot perform, such as `mount` with an anchor that is not in the target, gives no page, and the theorems say nothing about it.

## The namespace of svelte:element {#sec-annex-d-lean-pkg-16-special-elements-08}

The modules `SvelteRender/Pkg16SpecialElements08*.lean` (package 16-special-elements-08) model the namespace in which `svelte:element` creates its element: [[ref:sec-svelteelementnamespace]], [[ref:sec-elementcreationnamespace]] and [[ref:sec-createdynamicelement]]. `svelte-model element-namespaces` runs the definitions below; `tools/lean-packages/16-special-elements-08.js` generates `90-formal-pkg-16-special-elements-08` from it.

**Definitions.**

- `planOf` says what a node of the abstract syntax instantiates in a scope: a regular element, the element of a `svelte:element`, the content of a block, of `svelte:boundary` or of `svelte:head`, the items of an each block, or the template of a component or the body of a snippet. It uses the static contexts of the lowering of `render` (`FCtx`, `fragNs`, `clsU`, `elemNs`, `rootCtxCo`), which hand the static namespace down.
- `mF`, `mL`, `mI` and `mP` instantiate a fragment and give each element a new identity; `uF`, `uL`, `uI` and `uP` update an instance. The element of a `svelte:element` keeps its identity and its namespace while its tag is the same String ([[ref:svelte-element.tag-same]]); keyed items keep their content.
- `createNs` is ElementCreationNamespace: step 1 with the value of an `xmlns` attribute that is not a text, else `creationNs` of the static namespace. Namespaces are Strings.
- `staticNs` is SvelteElementNamespace as the specification writes it: a walk over the enclosing constructs (`Frame`). The machine does not use it. `occ` lists the elements that an instance shows for its `svelte:element`s, each with its enclosing constructs, in which a regular element stands with the namespace in which the machine created it.
- `Run` is the relation between a program and the states of its runs, a mount and any updates, each with the values of the props; `runAll`, which the command runs, gives such states (`runAll_run`).

**Theorems.** They hold for every program, every evaluation of JavaScript (`RCtx`) and every state of every run.

- `planOf_ok`, `static_ns`: the namespace that the contexts hand down is SvelteElementNamespace, and every shown element without an `xmlns` expression is in the namespace of steps 2 to 5 of ElementCreationNamespace.
- `svg_parent` ([[ref:svelte-element.ns.svg-parent]]), `foreign_object` ([[ref:svelte-element.ns.foreign-object]]), `svg_tag` ([[ref:svelte-element.ns.svg-tag]]), `xmlns_svg` ([[ref:svelte-element.ns.xmlns]]), `xmlns_other` ([[ref:svelte-element.ns.xmlns-other]]), `mathml_static`, `mathml_parent` and `mathml_xmlns` ([[ref:svelte-element.ns.mathml]]): the cases of the requirements. `Near` says which regular element encloses the place.
- `dynamic_xmlns` ([[ref:svelte-element.ns.dynamic-xmlns]]): the namespace of an element is given by the value that its `xmlns` attribute had in the state of the run in which the element was created. `update_keep`: later values do not change it. `ids_nodup`: no two elements have the same identity.
- `source_at`: the constructs that `occ` reads from the instance are those of the source. `At` places the nodes of a program on the syntax alone, as step 2 of SvelteElementNamespace walks: up to a component element, a snippet block or the root. Every shown element is one of a `svelte:element` of the program with that `xmlns` attribute, below exactly those regular elements and `svelte:element`s, and with the `namespace` option of its component. `near_src` and `foreign_object_src` restate `Near` and `foreign_object` with the ancestors of the source.
- `static_in_dynamic`, `svg_parent_dynamic`: step 2.c for a `svelte:element` as the ancestor; in one whose static namespace is SVG the element is an SVG element.
- `create_element`, `create_falsy`, `update_new`: what the machine makes of one `svelte:element` in any scope and context; `occs_dom`: the printed DOM has the elements that the theorems speak about.

**Simplifications.** Texts, `{@html}` markup and all attributes except `this` and `xmlns` are left out; a spread attribute is not an `xmlns` attribute. `svelte:component`, `svelte:self`, `svelte:fragment`, slots, declaration tags, attributes of `svelte:boundary` and tags that are not Strings give a model error. An exception ends the run: the `failed` snippet of a boundary is not modeled. An element with outros is removed at once. A name with a colon, which `createElementNS` splits, is not split. The namespaces of regular elements are those of [[ref:sec-namespaces]] without [[ref:sec-namespace-foreign-breakout]].

## Events in the containers of crossings {#sec-annex-d-render-pkg-22-custom-renderers-08}

`SvelteRender/Pkg22CustomRenderers08Events.lean` extends the page of package 12-events-05 with containers: `CPage.step` creates an element without a parent, which a crossing uses as its container, and connects it to any node or disconnects it at any time. `Pkg22CustomRenderers08Command.lean`, `Pkg22CustomRenderers08Examples.lean` and `Pkg22CustomRenderers08Axioms.lean` have the subcommand `render-pkg-22-custom-renderers-08`, the satisfiability of the hypotheses and the axiom audit.

- `container_events`, `container_events_element` ([[ref:renderer.cross.dom-container-events]]): event attributes, delegated or not, are reached by events wherever the container is.
- `container_confined`, `content_inside`: an event in the content of a container without a parent calls only handlers of nodes in the container.

Simplifications: a crossing is a mount into its container, since both make their target a delegation root; the custom renderer content around the container is not part of the page.

## Attributes of regular elements {#sec-annex-d-render-attributes}

`SvelteRender/Pkg02Markup09*.lean` and `SvelteSSR/Pkg02Markup09.lean` prove the requirements of [[ref:sec-attribute-value-evaluation]] and [[ref:sec-attribute-runtime-client]] on a model of an element with DOM properties. `svelte-model render-attributes` prints the attributes, the state as a form control, the other properties and the active element for each step, and the attributes of the server output.

**Definitions.** `Dom` is an element: its content attributes with their namespace, the value and the checkedness with their dirty flags, its text, and the properties without a content attribute. `Idl` gives the kind of each property (`PKind`: which attribute it reflects and how) and the value sanitization; the theorems hold for every `Idl`, and the executable uses `htmlIdl`. `route` is the case split of [[ref:sec-applyattribute]] for a name as written, `apply` performs a step, `create` and `update` evaluate the attributes in source order and apply those whose value is not SameValue to the previous one and, at the first application, those that are no nullish `value` (`kept`, step 6.b). `Reach` are the states after a creation, updates and changes by the user or a script. `Alone` says that no other attribute is applied to the same part of the element. `settle` runs the microtasks of `autofocus` over the elements of a page. `serverAttrs` is the start tag of the server.

**Theorems.**

- `single_expression`, `quotes_same`, `concatenation` and `concatenation_nullish` ([[ref:attr.eval.single-expression]], [[ref:attr.eval.concatenation]]).
- `static_name_exact` and `static_select_default` ([[ref:attr.runtime.static-name-exact]]); `static_attr` and `static_source` ([[ref:attr.runtime.static]]).
- `current`, `update_unchanged`, `update_changed_only` and `value_effect` ([[ref:attr.runtime.update]]). `current` is the base of the others: after every update the element shows the current value of an attribute.
- `stringified` ([[ref:attr.runtime.stringified]]), `property_set` ([[ref:attr.runtime.property]]), `boolean_current` and `boolean_empty` ([[ref:attr.runtime.boolean]]), `route_name` ([[ref:attr.runtime.case]]), `alias_case`, `server_alias` and `server_alias_plain` ([[ref:attr.runtime.alias-case]]), `xlink_set` and `xlink_spread` ([[ref:attr.runtime.xlink]], [[ref:attr.runtime.nullish-removed]]).
- `value_property`, `value_initial`, `value_update` and `value_reflecting` ([[ref:attr.runtime.value-property]]), `value_progress`, `spread_progress` and `server_value` ([[ref:attr.runtime.value-progress]]), `checked_property` ([[ref:attr.runtime.checked-property]]), `selected_shows` ([[ref:attr.runtime.selected]]).
- `default_value` and `default_checked` ([[ref:attr.runtime.default-value]]), `default_value_plain`, `default_checked_plain` and `default_edited` ([[ref:attr.runtime.default-value-plain]]).
- `autofocus_queued`, `autofocus_property` and `autofocus_focus` ([[ref:attr.runtime.autofocus]]), `muted_property` ([[ref:attr.runtime.muted]]).
- `event_not_attribute` and `server_from` ([[ref:attr.runtime.event-not-attribute]]), `event_uppercase` and `server_uppercase` ([[ref:attr.runtime.event-uppercase]]).

**Simplifications.** `class`, `style`, event listeners, the selection of a `select`, custom elements and a `type` attribute that is an expression are outside this model; an element with a spread attribute is modelled only for the key `value` ([[ref:attr.runtime.value-progress]]) and for one attribute in the XLink namespace (`spreadAttr`). A change of a `value` from `undefined` to `null` is applied, which is implementation-defined. `htmlIdl` lists the properties that the tests use; an unlisted name counts as a name without a property setter. A numeric property writes an integer. The theorems `value_property`, `value_update` and `default_value` are about controls whose value is a state of its own, not about the types of `input` whose `value` reflects the content attribute. Hydration is outside the model; its rules for attributes are in [[ref:sec-attribute-runtime-hydration]]. `serverAttrs` lowercases the names of an HTML element before `srvAttrs`, because `boolCovered` compares a name as written; it leaves out start tags with an attribute that the server does not write under its own name (`special`: `defaultValue` and `defaultChecked` in this spelling, [[ref:attr.server.default-value]], and the `value` of a `textarea` or a `select`).

## Units of blocks that are removed and selected again {#sec-annex-d-render-pkg-09-control-flow-10}

`SvelteRender/Pkg09ControlFlow10.lean` is a machine of if blocks with any number of `{:else if}` clauses, key blocks, and keyed and unkeyed each blocks, with and without `{:else}`, at any depth in elements with transition directives: `mount`, flushes (UpdateBranchSlot, [[ref:sec-updatebranchslot]], and step 3 of CreateEachBlock, [[ref:sec-createeachblock]]) and the end of outros ([[ref:sec-outros]]). Every node has a number, so that "the same DOM node" can be stated. `Pkg09ControlFlow10Inv.lean`, `Pkg09ControlFlow10Steps.lean`, `Pkg09ControlFlow10Slot.lean` and `Pkg09ControlFlow10Ends.lean` prove the invariants, `Pkg09ControlFlow10Flush.lean` what one flush does to the units of any block of any reachable state, `Pkg09ControlFlow10Reqs.lean` the requirements, and `Pkg09ControlFlow10After.lean` what holds of outros and shown units in later states. `Pkg09ControlFlow10Examples.lean` has states that satisfy the hypotheses, and `Pkg09ControlFlow10Axioms.lean` audits every theorem. The command `block-units` runs the same functions.

### Definitions {#sec-annex-d-render-pkg-09-control-flow-10-defs}

- `Scope`, `Expr`, `Key`, `Kind`: the values that an expression can refer to; an expression, which is any function of them; the key of a unit (a clause, the `{:else}`, a key, an item, a position) with SameValueZero for values; a block. `Kind.wants` gives the units that a block shows.
- `T`, `N`, `USt`: the template, the instantiated content with its numbers, and the state of a unit: shown, or being removed in an outro group with the outros that have not ended.
- `inst`, `upd`, `slotUpd`, `endN`: InstantiateFragment, a flush, the update of a block, and the end of outros. `tOf`, `outs`, `ins`: TransitionsOf ([[ref:sec-transitionsof]]) and its outros and intros. `Ev`: the history.
- `World`, `mount`, `Op`, `step`, `run`, `Reach`: the client and the states that any operations reach. `blocks`: every block of the content, and whether a unit around it is being removed.
- `Good`: content that is up to date in a scope. `frame`: the nodes and blocks outside of nested blocks. `Inst`: content that is an instance of a template.
- `Flushed`, `Removed`, `ItemRemoved`, `Kept`, `Created`, `StaysFor`: a block before and after a flush, and what the flush does to a unit.

### Theorems {#sec-annex-d-render-pkg-09-control-flow-10-theorems}

- `if_switch`, with `if_wants` and `fresh_nodes` ([[ref:if.update.switch]]); `if_resume` ([[ref:if.update.resume-outro]]).
- `if_local`, with `mem_tOf_el` and `direct_iff` ([[ref:if.elseif.local-transitions]]).
- `key_transition`, with `new_after_old` ([[ref:key.transition]]); `key_resume` ([[ref:key.resume-outro]]).
- `each_fallback_shows`, `each_fallback_removed` ([[ref:each.fallback]]); `each_fallback_resume` ([[ref:each.fallback.resume-outro]]).
- `each_remove` ([[ref:each.remove-transition]]), `keyed_remove` ([[ref:each.keyed.remove]]), `keyed_resume` ([[ref:each.keyed.resume-outro]]), `unkeyed_shrink` ([[ref:each.unkeyed.shrink]]), `unkeyed_resume` ([[ref:each.unkeyed.resume-outro]]).
- `flush_block`, `unit_kept`, `unit_removed`, `unit_goes_on`, `unit_created`: what a flush does to the units of a block. `unit_waits`: a unit that is being removed stays under any operations until its outro has ended, unless its block shows it again or is destroyed; `unit_ends`: it is destroyed when the outros of its group have ended.
- `ended_by`: an outro ends only by an operation that ends it. `leaving_waits`: a unit that is being removed waits for an outro of its group that has not ended. `shown_stays`: the end of outros, aborted ones included, never removes a shown unit. `if_shows`: what an if block shows in every reachable state.

### Simplifications {#sec-annex-d-render-pkg-09-control-flow-10-simplifications}

- Time is abstract: an operation ends a set of outros. How long a run takes, and that a bidirectional transition reverses from its progress, is in the clock models of chapter 13; the generated tests start no outro of a bidirectional transition before the intro of the new element has ended.
- An expression is a total function of its scope: no exceptions, and no effects of its evaluation. A flush evaluates all expressions of shown content; which ones a runtime evaluates again is not in the machine.
- A list with equal keys shows the first item of each key; [[ref:each.key.duplicate]] is in other modules.
- Units of an each block that are being removed come before the others. Their place is implementation-defined (Annex E); no theorem states it and the tests do not check it.
- The machine has no components, render tags, await blocks or `<svelte:element>`s, and no `animate:`.

## Snippet parameters with default values and patterns {#sec-annex-d-render-pkg-10-template-tags-09}

The modules `SvelteRender/Pkg10TemplateTags09*.lean` (package 10-template-tags-09) state what the names of a snippet parameter with a default value or a binding pattern read. They use the machine of [[ref:sec-annex-d-render-pkg-10-template-tags-06]] with the values, patterns and expressions of the model of package 09-control-flow-06, whose `bindP` is BindingInitialization of ECMA-262. The subcommand `snippet-params` runs the definitions on the abstract syntax of a component.

**Definitions.**

- `Pat.paths`, `stepP`, `walk`, `part`: each name of a pattern has an expression of its own, which follows the path from the argument to the part that the name is bound to: a property, a value of the iterator, a rest element, or a default value, which is evaluated only for undefined (step 3.b of [[ref:sec-rendersnippet]]).
- `paramsOf`, `scopeOf`: the parameters of a snippet block for the machine, and the snippet scope.
- `lateOf`: what a name gives that is not initialized: a `ReferenceError` on the server and in development mode, and otherwise a value `L x` that is a parameter of the model (step 3.c).
- `argRes`, `dfltRes`: what an argument, and a default value in the snippet scope, read and yield.

**Theorems.** All of them hold for all values of the state cells.

- `read_name`, `default_param`, `default_pattern`, `default_applies`, `default_not_evaluated`, `default_name`: a parameter has the value of its default value exactly when its argument is undefined or missing; otherwise the default value has no effect; its names are those of the snippet scope ([[ref:snippet.params.defaults]]).
- `default_follows`: after any assignments and a flush, the body of a render tag that is still shown has the same DOM nodes and effects, and an expression tag with the parameter shows the value that the default value has now ([[ref:snippet.params.defaults-reactive]]).
- `default_tag`, `param_shown`, `default_follows_inner`: the value is what the render tag shows; after every update, expression tags and attachments with a name of a pattern with a default value show it at every depth of the body, in elements, if blocks and each blocks ([[ref:snippet.params.defaults]], [[ref:snippet.params.defaults-reactive]]).
- `tdz_param`, `tdz_default`, `tdz_later`, `tdz_tag`: an evaluation that asks for a name that is not initialized throws a `ReferenceError`, and so does the render tag, on the server and in development mode ([[ref:snippet.params.defaults-tdz]]).
- `lazy_default`, `lazy_later`, `lazy_cause`, `lazy_tag`, `lazy_default_tag`: on the client outside development mode the evaluation goes on with a value `L y`, whatever `L` is; such a read is never the cause of an exception, and the body is rendered ([[ref:snippet.params.defaults-tdz.lazy]]).
- `param_destructured`, `formals_bound`: when BindingInitialization of the pattern completes, each name reads as the value that it binds; and the parameters together read as those of an ECMAScript function that is called with the values of the arguments ([[ref:snippet.params.destructuring]]).
- `param_throws`, `param_completes_iff`: when BindingInitialization throws, reading a certain name throws the same exception, and the names before it have values; so all names can be read exactly when it completes. Every part of the pattern has to bind a name ([[ref:snippet.params.destructuring]]).
- `nullish_param`, `nullish_tag`: an object or array pattern without a default value throws a `TypeError` for an argument that is undefined, null or missing, on both sides and in both modes ([[ref:snippet.params.destructuring-nullish]]).
- `Cmd.snippet_node`: the executable instantiates snippets with these parameters. `Pkg10TemplateTags09Examples.lean` shows that the hypotheses can be satisfied together.

**Simplifications.** Objects are their contents, without identity, getters or prototypes, and numbers are integers. Expressions are those of [[ref:sec-annex-d-render-tiny]], so a default value contains no closure (see [[ref:sec-annex-f-const-closure]]). A default value is not a derived but is evaluated at each read; so an attachment that reads the parameter runs again also when the default value is evaluated again with the same result, and the generated tests have no such case. An exception ends the rendering; error boundaries are not modelled. The model evaluates only the names that the body reads, on the server and in development mode too, where the reference implementation evaluates all parameters; whether an exception that no such name depends on is thrown is implementation-defined ([[ref:sec-annex-e-10-template-tags-list]]), and in the generated tests the body reads every name whose evaluation throws.

Generated tests: `tests/suite/90-formal-pkg-10-template-tags-09` (`tools/lean-packages/10-template-tags-09.js`).

## Bindings of named properties {#sec-annex-d-render-pkg-11-09}

`Pkg11Bindings09.lean` and `Pkg11Bindings09{Inv,Reqs,Media,Life,Command,Examples,Axioms}.lean`; command `bindings-named`; generator `tools/lean-packages/11-bindings-09.js`.

**Definitions.** `kindOf` gives, for the name of a binding, what it sets up: its events, the box options of its resize observers, its binding effect (a render effect or an `$effect`), and the effect that runs once. The machine `St` has the program state, the element, the listeners, observers and frame request, the scheduled effects, the variables of the binding, and the list of its actions (`Act`): the calls of \[\[Set\]\], the runs of the binding effect with the value that \[\[Get\]\] returned, and the operations on the element. A `Step` is a change by the program, a change of the element by the host (which includes the other bindings of the element and the user), an event, an animation frame, a report of resize observers with a box option, the settlement of a promise of `play()`, a flush, or the destruction. A flush (`pass`, twice) runs render effects, inserts new content, then runs the other effects. The accessors, the operations of JavaScript (`Js`), the setters and methods of the element and what the insertion does to it (`Host`), and the changes that make the binding effect due (`dep`) are arguments. `toArray` is the time range array of a `TimeRanges` object.

**Theorems.** All are for every state that a run reaches (`Reached`), with any steps in any order. Conditions such as "the last value read or written" are stated on the recorded actions, not on the variables of the machine.

- `step_replay`: the program state and the element after a step are what the program and the host made, with the recorded actions applied.
- `bind_open`, `bind_indeterminate` (`TwoWayOn`): [[ref:bind.open]], [[ref:bind.indeterminate]]. `natural_size`, `media_table` (`AssignsAfter`) and `buffered_after`: [[ref:bind.natural-size]], [[ref:bind.media.event-table]]. `toArray_spec`, `time_ranges`: [[ref:bind.media.time-ranges]].
- `current_time`, `current_time_tracks`: [[ref:bind.media.current-time]]. `bind_paused`, `paused_tracks`: [[ref:bind.media.paused]]. `playback_rate`, `rate_after_mount`: [[ref:bind.media.playback-rate]]. The `_tracks` theorems and `rate_after_mount` are about assignment bindings (`Lawful`).
- `runs_only_on_change`, `flush_writes`: after a flush, the binding effect does not run again and nothing is written to the element until a signal that \[\[Get\]\] read changes, so a flush never undoes a change that the host made. `listeners_stay`, `silent_after_destroy`: the listeners of BindProperty outlive the binding, those of the other media bindings do not.
- `element_size`, `resize_observer`, `unobserve`: [[ref:sec-bind-dimensions]].

**Simplifications.**

- One binding is modelled; the others of the same element are part of the host. That an implementation shares one ResizeObserver among elements is not modelled.
- The hypothesis `Tracks` (if no signal that \[\[Get\]\] read has changed, it returns the same value) stands for the reactivity machine of [[ref:sec-annex-d-lean]]. A flush runs only the effects of the binding; effects of the program that assign during a flush are steps between two flushes. An exception of a getter, a setter or a property setter is not modelled.
- Numbers are those other than NaN, up to IsStrictlyEqual, so 0 and -0 are one value. The media properties `currentTime` and `playbackRate` are never NaN.
- When the browser fires events, frames and reports is not modelled: they are steps in any order. A report with a box option with which the element is not observed does nothing.
- The binding is set up before its element is inserted. On an element with `use:` directives it is set up after that ([[ref:sec-bind-runtime-actions]]), which is not modelled. Effects that are paused while the element plays an outro are not modelled either.
- `bind:volume`, `bind:muted` and `bind:focused` are in other files.

## Which outros play and what waits for them {#sec-annex-d-render-transition-outros}

`Pkg13Transitions09*.lean` of SvelteRender (package 13-transitions-09) state which outros play, how long removed content stays, what happens when it is selected again, and outro groups ([[ref:sec-outros]], [[ref:sec-transition-svelte-element]]), for the machine that the subcommand `transition-outros` runs.

**Definitions.** `T` is a template of elements with transition directives, an initial `inert` value and what a teardown function reads (`Rd`), and of constructs (`Kind`) on a variable. A `World` has the variables, the time in milliseconds and the content `N`; a unit in it is shown or leaving (`USt`), with its outro group (`Grp`) and its teardown view. A manager (`Mgr`) has at most one run, from which its position follows. `tOf` is TransitionsOf, `upd` a flush at a construct, `pause` and `resume` what it does to a unit that it removes or selects again, `ready` says that all outros that a unit waits for have finished, and `settle` and `sweep` end the outros and destroy these units. `Reach` are the states after the first render and any flushes and frames. `Updates`, `Removes` and `Selects` say that a flush gets to a construct, removes a unit of it, or selects a unit again that is being removed; `InOn` is a declarative form of TransitionsOf.

**Theorems.** `Ids` and `Ok` are invariants of the reachable states: the units and elements have different ids, and in a unit that is leaving every outro of TransitionsOf has started. `outro_plays` gives the outros that a removal starts (`outro_local`, `outro_global`); `outro_immediate` and `outro_in_only` are the removals that wait for nothing. `outro_wait_start`, `outro_wait` and `outro_wait_end` give the life of a unit that waits, `outro_group_start` and `outro_group` that of an outro group. `outro_resume` with `resume_both`, `resume_out` and `resume_in`, `nested_global_resume` and `resume_removed` are about content that is selected again, `svelte_element_reselect` about the elements of a `<svelte:element>`, `outro_inert`, `leaving_inert` and `resume_inert` about `inert`, and `teardown_view` and `teardown_view_flush` about the values that teardown functions read. `Pkg13Transitions09More.lean` has the converses: `shown_stays` (a unit that was selected again is not destroyed later), `teardown_view_only`, `teardown_flush_only` and `teardown_flush_group` (a teardown function reads nothing else; during a flush it reads the values from before that flush, also for an item of an outro group that an earlier flush removed), and `inert0_created` and `inert0_start` (the `inert` value that is restored is that from the creation). `Pkg13Transitions09Examples.lean` has instances of the hypotheses.

**Simplifications.** The easing is linear, there is no delay, and the time is a natural number of milliseconds. The content has elements and no text nodes, and the order of the units in the document is not modeled. No effect writes state; `unmount`, a failure of a boundary and pending promises are left out. All outros that start at position 0 finish within the flush. The reading of a derived has no cache. A `<svelte:element>` that gets another tag name replaces its element at once, as in [[ref:transition.svelte-element.replace]], and `Removes` leaves this case out. The order of the starts in one operation is implementation-defined; the tests compare them sorted.

## Timing, order and hosts of actions and attachments (package 14-element-directives-09) {#sec-annex-d-render-pkg-14-element-directives-09}

`SvelteRender/Pkg14ElementDirectives09*.lean`, subcommand `directive-hosts`, generated tests `90-formal-pkg-14-element-directives-09`.

**Definitions.**

| Lean | Specification |
|---|---|
| `T`, `T.dyn`, `lowerRoot` | templates of elements with directives, special elements, blocks and components ([[ref:sec-instantiatefragment]]); `<svelte:element>` is a block whose key is the tag ([[ref:sec-createsvelteelement]]) |
| `N`, `N.eff`, `N.users` | the rendered nodes with identities, their effect tree, and its `user` effects in tree order ([[ref:sec-instantiateregularelement]], [[ref:sec-createdynamicelement]], [[ref:sec-instantiatecomponent]], [[ref:sec-applyaction]], [[ref:sec-applyattachment]]) |
| `mk`, `insert`, `destroy` | instantiation, insertion, DestroyEffect of a branch ([[ref:sec-destroyeffect]]) |
| `up`, `plan` | the `block` and `render` effects after a change ([[ref:sec-updatebranchslot]], [[ref:sec-createeachblock]]) |
| `St.created`, `flush` | CollectedEffects ([[ref:sec-createeffect]]) and RunUserEffects ([[ref:sec-runusereffects]]) |
| `mountPage`, `setPage`, `unmountPage`, `run` | the mount, a change of the scope, the unmount |
| `Rule`, `Nest`, `Source` | the order of [[ref:sec-element-directive-application-order]] between two hosts of a page, its part about nested hosts, and the source order for one host |
| `Occ`, `Stays` | a part of the template that is rendered in a scope; a place that stays in a change |
| `Built`, `Reach` | a page before the flush of a mount or change, with the page before it; the pages that occur |

**Theorems.**

- `use_timing`, `step_full`, `new_element`, `conf_dom` ([[ref:use.timing]]).
- `use_order_nested`, `use_order_mount`, `up_created` (parts of [[ref:use.order.tree]]; `Examples.not_document_order` is a change in which elements that are not nested are out of document order, [[ref:reactivity.effect.order-update]]).
- `use_order_pre`, `use_order_effects` ([[ref:use.order.effects]]); `use_order_svelte_element` ([[ref:use.order.svelte-element]]).
- `order_inside`, `order_component`, `new_component`: the same, stated for an element of the template and what is in its content (`Occ`), with what runs for each host (`Serves`).
- `use_order_destroy`, `removed_host`, `use_order_unmount`, `called`, `use_kept` ([[ref:use.order.destroy]]), for all branches that one block destroys in a change (`N.OfBlock`); `Examples.destroy_not_document_order` is a change in which two blocks destroy branches and the teardowns are not in document order.
- `new_special`, `special_mount`, `special_calls`, `lower_special` ([[ref:use.special-elements]], [[ref:attach.special-elements]]).
- `dyn_first`, `dyn_old`, `dyn_new`, `dyn_same` ([[ref:use.svelte-element]], [[ref:attach.svelte-element]]).
- `up_conf`, `up_tr`, `up_stays`: after a change the nodes are those of the template in the new scope; what a change keeps, creates and destroys; what happens at a place that stays.

**Simplifications.**

- The branches of an each block are in document order in the effect tree, also after a move, as in the reference; [[ref:sec-createeachblock]] does not say that the effects move.
- Expressions are functions of the scope and do not throw; exceptions, `update` and what an action or attachment reads itself are in packages 05 and 07.
- Every expression is evaluated again in every change; for attachments only a different function counts.
- `$effect`s have no dependencies: they run once. A `$effect.pre` runs at the instantiation.
- There are no transitions, `await` blocks, error boundaries or `bind:this`; a removal is immediate.
- Two branches of a block with the same key are paired in order; `Stays` is about the first branch with a key.
- That the `Window`, the `Document` and the body are the objects of the page is checked by the tests; in the model a target is a name.

## Component elements and roots with transitions {#sec-annex-d-render-pkg-15-components-10}

The modules `SvelteRender/Pkg15Components10*.lean` (package 15-components-10) put component elements, dynamic component elements ([[ref:sec-instantiatecomponentelement]]) and the mounted root ([[ref:sec-mount-functions]]) into the machine of units, managers and runs of `SvelteRender/MotionUnits.lean`. The operations on units are those of that machine: `slotUpd` is UpdateBranchSlot ([[ref:sec-updatebranchslot]]), and `pauseUnit` and `resumeUnit` are PauseTransitions and ResumeTransitions. The subcommand `component-motion` runs `run` on the pages of the generated tests.

**Definitions.**

- A template (`CNode`) has elements with transition directives and a text, `#if` blocks, component elements and dynamic component elements, nested in any way. An expression is a state variable or a prop of the instance; `argsAt` gives the props of an instance.
- `instC` instantiates a template and schedules its intros, and `updC` updates it after a write. A dynamic component element is a branch slot that is not a scoping block, with the component as its key; an `#if` block is one that is. The root is the only unit of a slot of its own (`rootT`), which `unmount` with `outro: true` pauses.
- A page (`Page`) has the state of the machine, the texts, the value of `bind:this` of each component element, and the promise of `unmount`. `step` performs an event: writes with a flush, an animation frame, or `unmount`. `run` performs a list of them after `mounted`.
- `At` says where a dynamic component element is in the tree, with the conditions (`Guard`) under which the blocks around it keep their branches. `Shows` says that its slot shows an instance with the content of the component for the current values of the arguments.
- `outrosOf` and `introsOf` are the runs that the directives of TransitionsOf some content request ([[ref:sec-transitionsof]]). `mem_outrosOf` and `mem_introsOf` state their members with the declarative `Holds` of package 13-transitions-02. `Dir` says the same on the templates: a directive of an element that the content shows, with whether an `#if` block of the templates encloses it. `Playing S q` says that a run that reports to the removal `q` has not finished.

**Theorems.** `run_ok` proves for every page that a list of events reaches that the tree has the form of the template for the current values (`Cf`), that the elements of the tree are those of the document, that each destroyed element has had one teardown, and that no outro of a removal that was not cancelled is aborted or replaced before it has finished (`Hn`, `Pkg15Components10Outros.lean`). So a unit leaves only because its outros have finished.

- `dynamic_switch`: [[ref:component.dynamic.switch]]. `dynamic_same`: [[ref:component.dynamic.same]]. `dynamic_resume`: [[ref:component.bind.this.dynamic-resume]].
- `unmount_outro`: [[ref:component.unmount.outro]]. `unmount_none`: [[ref:component.unmount.outro-none]].
- `mount_intro`, `mount_no_intro`: [[ref:component.mount.intro]].
- `outros_page`, `outros_unit` and `intros_page` give the outros of `unmount` and of a switch and the intros of `mount` in terms of `Dir`.

**Simplifications.**

- Those of `MotionUnits.lean`: the machine has one state for each time. A run whose configuration has a duration, but which has nothing left to play, such as the outro of an intro that has just started, finishes in the step that requests it; an implementation finishes it after the call returns. The tests compare what `unmount` has done when it returns only if no such run finished ([[ref:transition.run.zero]]).
- Runs that end at the same time end in the order in which the runs were requested. [[ref:sec-runtransition]] takes the order in which step 7 of [[ref:sec-startrun]] created their animations, which is another one if a run has a delay, because its animation is created when the delay ends. If the other run removes the element first, its end event is not dispatched. The random tests do not compare these events. The theorems speak about elements, teardowns, the binding and the promise, not about these events.
- The numbers of the component elements are distinct (`Prog.Distinct`): a component that is used at several places has a copy of its template at each. The theorems need it to name the instances of an element.
- How long a run plays is not a subject of these theorems ([[ref:sec-transition-run-requirements]]); the tests compare the times. Transition functions do not throw, and the keys of dynamic component elements are components or null. There are no `#each`, `#key` and `#await` blocks. Texts are written by the flush, and `onDestroy` is the teardown of the marker of an instance.

## The element of svelte:element {#sec-annex-d-lean-pkg-16-special-elements-09}

The modules `SvelteRender/Pkg16SpecialElements09*.lean` (package 16-special-elements-09) model the element that a `svelte:element` shows during a run: [[ref:sec-createsvelteelement]] and [[ref:sec-createdynamicelement]]. `svelte-model svelte-element` runs the definitions below; `tools/lean-packages/16-special-elements-09.js` generates `90-formal-pkg-16-special-elements-09` from it.

**Definitions.**

- `Node` is a template: text runs, nodes that render nothing, regular elements, `svelte:element`s, `#if` blocks without else, and boundaries with a failed snippet. `Item` is an item of a start tag: an attribute, event attribute, `class:` or `style:` directive, `use:` action, attachment, `bind:this` or intro.
- `World` is the environment: the evaluation of JavaScript (`RCtx`), the values for ApplySpreadAttributes, the facts of the element that a name creates (custom element, property setters), the names that the DOM accepts, the exceptions, and development mode.
- `stepL` and `stepN` instantiate a fragment (no instance before) or update it (`Inst`), or throw. Each new element has a number that was not used before; the acts of a step (`Act`) are the warnings, teardowns, calls of actions and attachments, bindings and intros. `applyTag` applies a start tag: with the operations of [[ref:sec-applyspreadattributes]] on a `svelte:element` and with those of [[ref:sec-applyattribute]] on a regular element.
- `Page`, `mount`, `step` and `run` are a mounted component: its instance, the variables of its `bind:this` directives, its log, and the exception that left a mount or a flush. `srvL` is server rendering without attributes.
- `Live` lists the nodes at the places that are shown, each with its instance and scope; `Both` those that an update keeps the surroundings of, with the instances before and after it.

**Theorems.** They hold for every template, every environment and every run.

- `ok_stepL`, `run_shows`: after a step the instance is that of the scope, and no element is in the page twice. `both_step`: at a place that is kept, an update does the step of the node there.
- `applyTag_dyn` and, on the server, `dyn_with_spread`, `dyn_spread_eq`, `dyn_attrs`, `dyn_attr` (`SvelteSSR/Pkg16SpecialElements09Server.lean`): the start tag has the attributes of that of a regular element with a spread attribute ([[ref:svelte-element.attributes]], [[ref:svelte-element.create]]).
- `create`, `create_like_regular` ([[ref:svelte-element.create]]), `applyTag_agree`, `keep_like_regular` ([[ref:svelte-element.attributes]]): the element is the one of a regular element with the name of the tag, when it is created and after each update, for start tags on which the rules for a spread attribute and for a regular element agree (`Agree`), custom elements and boolean attributes with Boolean values included.
- `custom_element_props` ([[ref:svelte-element.custom-element-props]]): an attribute is the property of the custom element that is there now, or the content attribute of an element without that property.
- `tag_change` ([[ref:svelte-element.tag-change]]): the new element and its content are new, the old ones are gone, and their teardowns ran. `bind_this_replaced`, `bind_this_null` ([[ref:svelte-element.bind-this-null]]), `bind_this_current`: the variable holds the element that is shown, or null after a falsy value.
- `replaced_no_intro`, `shown_intro`, `block_like` ([[ref:svelte-element.intro]]): no intro runs for an element that replaces another one; after a falsy value the intros run as for an `#if` block.
- `invalid_name`, `invalid_name_mount`, `invalid_name_boundary`, `invalid_name_uncaught`, `invalid_name_update` ([[ref:svelte-element.invalid-name-client]]): the exception of the DOM, handled like that of an expression at the same place. `Reaches` says that a mount or an update gets to a node at any depth; `Reaches.throws`, `invalid_name_flush` and `invalid_name_innermost`: an exception there leaves the flush, or the innermost boundary with a failed snippet handles it.
- `invalid_this`, `invalid_this_mount`, `invalid_this_reached`, `invalid_this_server` ([[ref:svelte-element.invalid-this-value]]) and `void_warning`, `void_warning_mount`, `void_warning_server`, `no_warnings` ([[ref:svelte-element.void-content-warning]]): the error and the warning of development mode, on the client and on the server. `void_warning_exact`, `void_warning_once` and `no_void_no_warning`: one warning for each such element, and none for any other node.
- `Pkg16SpecialElements09Examples.lean`: the hypotheses hold for the environment of the command and a template with every kind of item.

**Simplifications.** An element is removed at once: outros and their resumption are in the model of transitions. An action returns `update` and `destroy`; an exception of a directive is thrown when the element is instantiated. The template does not read the variables of `bind:this`. A truthy value that is not a String is outside the model in production mode and after the first instantiation. The `xmlns` attribute, the special steps for form elements, `onerror` and `reset` of a boundary, exceptions inside a boundary on the server, and hydration are not modelled.

## Spread attributes on the client {#sec-annex-d-render-spread}

`SvelteRender/Pkg02Markup10*.lean` and `SvelteSSR/Pkg02Markup10.lean` prove requirements of [[ref:sec-spread-attributes]] and [[ref:sec-applyspreadattributes]] on the elements with DOM properties of [[ref:sec-annex-d-render-attributes]]. `svelte-model render-spread` prints the attributes and the state as a form control for each step, and the attributes of the server output.

**Definitions.** `itemsValue` evaluates the attributes and spread attributes of a start tag in source order, `step6` is step 6 of [[ref:sec-applyspreadattributes]] for one key, and `spreadApply` is the whole operation. `Reach` are the states of an element after any number of applications and changes of other parts of the element by the user or a script. `Alone` says that no other name is applied to the same part of the element. `Shows` says how an element shows the value of a name.

**Theorems.**

- `source_last`, `spread_shows` and `spread_string` ([[ref:attr.spread.merge]]): the last value of a name in source order is the one that the element shows after every application.
- `page_current` ([[ref:attr.spread.update]]): `Page` couples the reactivity machine and the element, which only the runs of the `render` effect change. After every flush that ends normally the element shows the attributes of the start tag in the current state, also when the flush did not run the effect (`flush_keeps`). `page_example` is such a page.
- `spread_removed` ([[ref:attr.spread.removed]]), `step6_skipped`, `step6_unchanged`, `attr_from_items` and, on the server, `server_skipped` ([[ref:attr.spread.skipped]]).
- `input_clear_value`, `input_clear_checked`, `input_create_value`, `input_create_checked` and `input_unchanged` (a value that did not change is not applied again) ([[ref:attr.spread.input-clear]]), `spread_value` and `value_no_attribute` ([[ref:attr.spread.value]]).
- `spread_boolean` and `spread_selected` ([[ref:attr.spread.boolean]]), `spread_boolean_string`, `static_text`, `server_boolean_string` and `server_empty_string` ([[ref:attr.spread.boolean-string]]).
- `spread_class` and `class_convert` ([[ref:attr.class.spread]]).

**Simplifications.** The model follows the requirements where the steps differ from them: a function value of a name that is no event handler is not applied, and a String value of `autofocus` or of `selected` on an `option` makes the attribute present. A `value` that becomes undefined or null is cleared on a `textarea` as on an `input`; clearing leaves the content attribute as the default value makes it. Custom elements, event handlers, `class:` and `style:` directives, scoping classes, the selection of a `select` and a change of the `type` of an `input` are outside this model. The theorems about the value are about controls whose value is a state of its own. `Page` takes no value for a run that throws, and an effect that is destroyed and created again has a new element.

## Accessors of bindings {#sec-annex-d-render-pkg-11-10}

`Pkg11Bindings10.lean` and `Pkg11Bindings10{Inv,Component,Element,Command,Examples,Axioms}.lean`, and `SvelteStdlib/Pkg11Bindings10{,Examples,Axioms}.lean` for store subscriptions; commands `pkg-11-bindings-10`, `store-assignments` and `pkg-04-state-08`; generator `tools/lean-packages/11-bindings-10.js`.

**Definitions.** `Target` is what a directive binds: a state variable, a derived, a member expression with a computed key, or a getter and a setter that are any programs of the machine of deriveds, effects and objects (`SvelteReactivity/Pkg05DerivedEffects02Machine.lean`). `Target.accessors` is BindingAccessors ([[ref:sec-bindingaccessors]]), and `bindProperty` is BindProperty ([[ref:sec-bindproperty]]). `propsObj` is the props object of a component element with attributes, spread attributes and directives. A `Page` has elements, effects, an instance script and a component element whose component expression is any program; `Page.run` creates it and performs operations: code of the page, reads and assignments of props by the child, events of elements, and flushes. `BoundProp` says that a directive binds a prop of the current instance. In SvelteStdlib, `Assignment` is what [[ref:sec-store-subscription-assignment]] requires before the call of `set`.

**Theorems.** They hold for every state that `Page.run` reaches (`run_ok`).

- `component_get`, `component_get_unassigned`, `component_get_reruns`: [[ref:bind.component.get]]. `component_set`, `component_set_variable`, `readers_round`, `readers_run`: [[ref:bind.component.set]]. `component_function`: [[ref:bind.component.function]].
- `current_instance`, `same_place`, `bind_this_new`: [[ref:bind.component.dynamic]]. `precedence`: [[ref:bind.component.precedence]].
- `event_sets`, `effect_writes`: [[ref:bind.runtime.function]]. `readonly_no_getter`: [[ref:bind.runtime.function-readonly]]: the page behaves in the same way with any other getters of its read-only bindings.
- `member_place`, `setProp_assigned`, `member_event`: [[ref:bind.runtime.member]], with `set_deep` and `get_missing` of `Pkg04State08Reqs.lean` for keys that a state proxy does not have. `derived_place`, `event_overrides`, `child_overrides`: [[ref:bind.accessors.derived]].
- SvelteStdlib: `binding_set`, `event_store`, `child_store`, `child_event_store`, `assignment_heap`: [[ref:bind.runtime.store]].

**Simplifications.** A page has one component element. A flush evaluates the component expression, creates the new instance and assigns its `bind:this`, then runs the effects, and repeats this, at most 20 times, until the component is up to date; `current_instance` has the condition that this ended. The new instance is created, and assigned by `bind:this`, before the old one leaves. An element is an object whose property holds the value without conversion, and the binding of the property `value` of form controls is not modelled here. In this machine, an assignment of a property that a state proxy does not have does nothing; the test of such keys uses the command `pkg-04-state-08`. The path of a member expression rooted at a store subscription is the list of its keys at the time of the assignment. A component instance is an opaque object. Stores are modelled in another machine, without elements: an event is [[Set]] with the value of the element.

## Package 13-transitions-10: animations of keyed each items and fixing {#sec-annex-d-lean-pkg-13-transitions-10}

The modules `SvelteRender/Pkg13Transitions10*.lean` prove the runtime requirements of [[ref:sec-animate-directive-runtime]] on a machine with one animated each block. `svelte-model animate-items` runs the same definitions; `tools/lean-packages/13-transitions-10.js` generates `90-formal-pkg-13-transitions-10` from it.

**Definitions.**

- `Host` is the layout: the bounding rectangle and the computed `position`, `width` and `height` are functions of the document (`Dom`: the elements of the items in order, the elements that are being removed, the inline styles, and the Web Animations of the runs with their progress). It is a parameter of the machine.
- `Prog` is the component: the transition directives of the element of an item, the function reference and the parameters expression of its `animate:` directive as functions of the state, the animation functions, and the initial inline styles.
- `flush` follows [[ref:sec-animateeachupdate]]: `moving` (steps 1 to 3), `resumeAll` with `unfix`, `place` (step 4), `fix` (step 5), `pauseAll` (step 6), and `applyAnim` for each item ([[ref:sec-applyanimation]]). `finish` performs what is on the microtask queue, the runs that are due, and the removal of finished outro groups. `frame` is an animation frame: a run starts and finishes at the first frame at or after the time at which it is due.
- Other operations set inline styles, and start and cancel animations of user code. `Reach` are the states after `mount` and any operations.
- `Run` is a transition run; the runs of transitions and animations are played by the same functions, with `startTiming` of `MotionRun.lean`.

**Theorems.**

- `animate_run`: [[ref:animate.run]], [[ref:animate.run.unchanged]], [[ref:animate.run.resumed]], [[ref:animate.params]] as one equivalence for the calls of a flush. `animate_document` describes the document in which `to` is measured. `animate_unchanged`, `animate_resumed`, `animate_params` and `animate_only_flush` are its parts.
- `animate_play_run`, `animate_play`, `animate_progress`, `animate_ticks`, `animate_begins`, `animate_play_frame`, `animate_play_flush`, `animate_styles` (the progress with which the styles of `css` apply), `animate_play_delay_only` and `animate_play_zero` (animations with the duration 0): [[ref:animate.play]].
- `animate_no_events`, `animate_silent`: [[ref:animate.no-events]]. `animate_abort`, `animate_aborted` (an aborted run stays without styles and calls of `tick`): [[ref:animate.abort]].
- `animate_fix`, `animate_fix_out`, `animate_fix_document`: [[ref:animate.fix]]. `animate_fix_positioned`: [[ref:animate.fix.positioned]]. `animate_unfix`: [[ref:animate.unfix]], over any operations between the removal and the new selection. `animate_unfix_unchanged`: an item that its last removal did not fix keeps the inline styles that it has just before the flush, also those of an earlier fixing that user code changed.
- `Pkg13Transitions10Examples.lean`: the hypotheses hold for a small component.

**Simplifications.**

- The configurations of animation functions have a delay and a duration that are not negative (`Prog.Timed`); the functions do not throw. A deferred configuration ([[ref:sec-transition-deferred]]) is taken as the configuration that it returns in the same flush, which the tests check. Transition directives are local, and their configuration does not depend on the state.
- The effects of a flush write the state that the directive reads once, before the animations start, and do not change the collection. Only the four inline styles that fixing writes are modelled. Of a `css` function, the model has whether its styles apply and the progress. The tests compare that progress only for the identity easing, because the number of keyframes is implementation-defined. The element of an item does not change; the test `13-transitions/animate-svelte-element-tag-change` covers a `<svelte:element>` whose tag changes.
- An item with an animation is not fixed, as in the reference; Annex E leaves that open.
- An animation of an element that is destroyed is aborted. The reference lets its `tick` go on; the tests compare only elements in the document.
- The order of the calls and events of one flush, and the place of removed items, are implementation-defined. The tests sort the calls and events, and their layout does not depend on that place.

## Slot elements and slot content {#sec-annex-d-lean-pkg-91-annex-b-legacy-11}

`SvelteRender/Pkg91AnnexBLegacy11*.lean` models [[ref:sec-legacy-slots]] at run time, on the client and on the server. It uses the expressions, scopes and evaluation of the package 10-template-tags-06.

Definitions:

- `Src` is a parsed template; `classify` is ClassifyElement for slot elements and `svelte:fragment`, and removes comments unless they are preserved; `Nd` is the result.
- `content`, `present` and `Up.fill` compute the slot map from the children of a component element. `Up` is what a component instance has received: the children, the `let:` directives, and the scope of the parent with what the parent itself has received.
- `resolve` gives the head of a node and the fragments below it, each in its scope. RenderSlotElement ([[ref:sec-renderslotelement]]) is its case for a slot element. `slotProp` is a slot prop, and `bindLets` are the bindings of `let:` directives.
- `mL`, `mN`, `mPs` instantiate, `uL`, `uN`, `uPs` are a flush, and `sL`, `sN`, `sPs` the server. `Reach` are the states after a mount and any number of assignments and flushes.
- `shL` says that instances show the present values of the state; `At` is a position in the instances; `CompAt` and `SlotAt` are a component element and a slot element of a run with their instances. The slot element can be anywhere in the template of the component, also in slot content that the template passes on.

Theorems:

- `mount_spec`, `flush_spec` and `reach_good`: every reachable state shows the present values, and no identity or state cell belongs to two instances. `idle`, `untouched`: a flush keeps what does not depend on a changed state cell.
- `slot_everywhere`: every slot element of a run is a slot element of the template of a component instance (`SlotAt`), wherever it is rendered. `slot_element`: what a slot element shows in a reachable state. `named`, `default`, `slot_attribute`, `fallback`, `fallback_empty`, `comment_preserved`, `comment_dropped`, `forward`, `forward_everywhere`, `slot_attr_rendered`, `slot_attribute_component`, `fragment_slot` and `fragment_default` are the cases of the requirements.
- `content_scope`, `content_updates`: the scope of slot content. `slot_props`, `slotSc_let`, `slot_props_element`, `slot_props_update`, `slotProp_attr`, `slotProp_spread`, `slotProp_none`: slot props.
- `instances_distinct`, `instances_independent`: the instances of slot content.
- `shadowroot`, `shadowroot_rendered`: `slot` elements in a shadow root.
- `server`, `server_slot`: the server output. `runes_mode`: the modes.

The executable `svelte-model slot-content` runs these definitions; `tools/lean-packages/91-annex-b-legacy-11.js` generates the tests.

Simplifications:

- A `let:` directive has a name as its pattern; the other patterns, snippets that fill a slot, the `children` prop and `$$slots` belong to the package 91-annex-b-legacy-12. `svelte:element` is not in the model.
- A component element denotes a fixed component; `svelte:component` with a changing value is specified in [[ref:sec-legacy-dynamic-components]].
- White space text is kept as it is in the source; the tests compare modulo white space. Adjacent texts are separate text nodes.
- Each blocks have no key, index or else fragment. A regular element has no spread attribute.
- A component is its props, state variables with initial values, and template; it has no effects. Expressions have no side effects. An expression that throws ends the run.
- A flush evaluates every expression again; what changes in the document is the same as with a flush of the changed parts only.
- A comment that is the only content of a component element is rendered; this is implementation-defined ([[ref:sec-annex-e-markup]]), and the reference client renders an empty one.
- The mode of a component has no effect in the model. Hydration is not in the model; the tests run it.

## The class and style attributes {#sec-annex-d-render-class-style}

`SvelteRender/Pkg02Markup11*.lean` and `SvelteSSR/Pkg02Markup11*.lean` prove the requirements of [[ref:sec-class-attribute]] and [[ref:sec-style-attribute]] for regular elements without `class:` and `style:` directives. `svelte-model class-style-attributes` prints, for each step, the exact `class` attribute and the declarations of the inline style of every element, and the two attributes of the server output.

**Definitions.** `Shape` is what ToClassValue and ToClassAttribute distinguish of a value. `clsx` computes Clsx ([[ref:sec-toclassvalue]]) with a bound on the nesting of arrays, and the relation `Clsx` is the operation without a bound. `classOf` and `styleOf` are the class String and the style String of a start tag in a scope; with a spread attribute they are those of the last value of the merged object. An element (`El`) has its `class` content attribute as a String or none and its inline style as a declaration block or none, with what the runtime remembers of the last run. `create`, `hydrate` and `update` change it, and `Reach` are the states that they reach, for a hydration from any attributes that are not part of the template. `serverTag` is the text of the start tag in the server output; `folded` is what the compiler writes for expressions that it knows.

**Theorems.**

- `reach_now`: in every reached state the two attributes are those of the start tag in the scope of the last run.
- `class_string` and `class_string_forms` ([[ref:attr.class.string]]), `class_static_empty` and `merged_bare` ([[ref:attr.class.static-empty]]), `class_nullish` and `class_removed` ([[ref:attr.class.nullish]]), `class_quoted` ([[ref:attr.class.quoted-expression]]), `class_primitive` ([[ref:attr.class.falsy-primitive]]), `class_svg` ([[ref:attr.class.svg]]).
- `class_object` ([[ref:attr.class.object]]) and `class_array` ([[ref:attr.class.array]]); `clsx_sound`, `clsx_complete` and `clsx_unique` relate the computation to `Clsx`, and `keysText_eq` gives the text for keys that can be empty. `converted_object`: an array or object value is converted in every form but a quoted single expression without a spread attribute; a regular expression literal is excluded by a hypothesis, as it is by the requirements.
- `class_update` and `class_effect` ([[ref:attr.class.update]]), `style_update` and `style_effect` ([[ref:attr.style.update]]): a run gives the attribute of the new value, and after a flush the last run has read the current state, also inside state proxies. `class_shown` and `style_shown` join them: after a flush the element, whatever its earlier runs wrote, shows the value of the current state.
- `style_string` ([[ref:attr.style.string]]), `style_nullish` and `style_removed` ([[ref:attr.style.nullish]]).
- `server_class`, `server_class_empty` ([[ref:attr.class.server]]), `server_static_empty` and `server_style` ([[ref:attr.style.server]]): the attributes that the HTML tokenizer reads from the server output. `server_hydrates`: they satisfy the hypotheses of the hydration. `server_text`: the text of the start tag, for every value.
- `writeClass_setClass` relates a write to that of the model of `class:` directives.

**Simplifications.** Directives and scoping classes are not described here ([[ref:sec-class-directive]], [[ref:sec-style-directive]]), nor is `svelte:element`, whose attributes are evaluated like those of an element with a spread attribute. The attributes are found by the names `class` and `style` as written. The oracle of the executable gives the own properties of an object for the `for-in` statement of Clsx, and ToString for the conversion with the default hint. The CSS tokenizer, the known properties and their values are parameters. A value with U+0000 is excluded from the theorems that read the server output with the tokenizer, U+000D is written as a character reference, and other attributes of the start tag are left out. The mutation in place of an object that is a quoted value is implementation-defined and not modeled.

## Evaluation of const tags {#sec-annex-d-render-pkg-10-template-tags-11}

The modules `SvelteRender/Pkg10TemplateTags11*.lean` (package 10-template-tags-11) are about const tags at run time ([[ref:sec-const-tag-runtime]]): their values, the runs of their initializers, their order, and the snippets that read them. Expressions and patterns are those of package 09-control-flow-06. The subcommand `const-tags` runs the definitions on the abstract syntax of a component.

**Definitions.**

- `Store`: the state variables with the number of their changes, a cell for each const tag, and the log of the runs of initializers. A cell keeps the values or the exception of the last run ([[ref:reactivity.derived.error-value]]), its version, and its dependencies. `get`, `refresh`, `check`: a read of a derived ([[ref:sec-get]]); `evalTag` runs the initializer.
- `declare`: EvaluateConstTags ([[ref:sec-evaluateconsttags]]); `legacyOrder`: LegacyTagOrder ([[ref:sec-legacytagorder]]). Names of const tags that have not been evaluated are bound to `late`.
- `Nd`, `upF`: templates with texts, elements, if blocks, each blocks, component elements with snippet props, and boundaries; the creation and the update of an instance. `Reach` are the instances after any updates, `At` the fragments in them.
- `tagVal`, `scopeP`, `puF`: the same without a store: every initializer is evaluated anew.
- `Item`, `openD`, `upB`: a boundary whose content has declaration tags ([[ref:sec-evaluatedeclarationtag]]), with patterns. `ReachB`: its instances after updates, between which other parts of the component run.

**Theorems.** They hold for every template, every scope and every reachable instance.

- `upN_spec`: an instance with its store is the one of `puF`, exceptions included.
- `const_value`, `tagVal_spec`, `tagVal_id`, `pick_bound`, `eager_values` ([[ref:const.value]]); `const_update`, `const_update_new` ([[ref:const.reactive]]); `const_position` ([[ref:const.before-use]]).
- `const_runs`, `update_runs`, `first_read`, `creation_lazy`, `no_change` ([[ref:const.lazy]]): the runs, those that throw included, are counted against the changes of the names that the initializer references; in one update an initializer runs at most once, and only if something that its last run read is not up to date.
- `legacy_initializer`, `legacy_refs_before`, `legacy_order`, `legacy_creation` ([[ref:const.legacy-order]]); `legacyOrder_sound`, `legacyOrder_cycle`, `legacyOrder_acyclic`: LegacyTagOrder finds an order exactly if there is no cycle.
- `forward_reference` ([[ref:const.forward-reference-runes]]), `forward_lazy` ([[ref:const.forward-reference-runes.lazy]]), `server_runs` ([[ref:const.server]]).
- `snippet_reference`, `snippet_throws`, `nested_reference` ([[ref:snippet.props.const-reference]]).
- `boundary_failed`, `boundary_pending`, and with declaration tags `decl_value`, `decl_initial`, `reachB_scope`, `failed_declarations`, `pending_declarations` ([[ref:snippet.props.boundary-const-reference]]).
- `Pkg10TemplateTags11Examples.lean`: the hypotheses can be satisfied together.

**Simplifications.**

- An object that a program creates is its contents, without an identity. There are no closures (a closure that reads a later const tag is [[ref:sec-annex-f-const-closure]]) and no `$state` proxies.
- On the client outside development mode, an initializer reads an unspecified value for every const tag that follows it, also after that one has been evaluated. A const tag that reads itself while it runs at the creation is a ReferenceError.
- After a run, a const tag with a destructuring pattern counts as changed, and so does one whose run threw.
- Each blocks have no key; an item is a derived of the collection and the position. A component is given by the snippets that its template renders.
- The const tags of a boundary are evaluated again for its snippet, when they are read; with declaration tags, the snippet has the scope of the content. The numbers of the state variables of a declaration tag are given in advance, and such a boundary is a definition of its own (`upB`) beside the templates `Nd`. An exception of a declaration tag or of the snippet `pending` leaves the boundary. With `transformError` the server shows `failed`; its parameter is left out.
- `legacy_order` and `legacy_creation` assume that the patterns of const tags in legacy mode reference no const tag that is evaluated later (`PatternsOk`), since LegacyTagOrder orders by the initializers and what such a pattern reads is implementation-defined; `legacy_initializer` and `legacy_refs_before` do not.

**Generated tests.** `tools/lean-packages/10-template-tags-11.js` writes `tests/suite/90-formal-pkg-10-template-tags-11` (28 tests). Seven of them fail with the reference implementation ([[ref:sec-annex-f-boundary-snippet-declarations]], [[ref:sec-annex-f-boundary-const-before-declaration]], [[ref:sec-annex-f-const-forward-pattern]]).

## Setup, events and checks of bindings {#sec-annex-d-render-pkg-11-11}

`Pkg11Bindings11.lean` and `Pkg11Bindings11{Heap,Inv,Reach,Reqs,Events,Command,Examples,Axioms}.lean`; command `bindings-setup`; generator `tools/lean-packages/11-bindings-11.js`.

**Definitions.** `Sys` is a page: elements with the items of their start tags in source order (attributes, spread attributes, event attributes, directives), the steps of an async instance script, effects and block effects of the program, and deriveds. Its state `G` is that of the machine of Annex D.1 for package 05-derived-effects-02, whose operations are used as they are; the elements are ordinary objects of it, and the active reaction and its run record are part of the state, which listeners unset and restore (`outside`). `planEl` is the ordered list of tasks of an element: the checks of its directives, the effect of its attributes, its bindings, its event attributes. A task waits until the steps that it needs (`need`) have completed. `setup` is the setup of a binding: BindProperty, BindValue, BindChecked or `bind:this`. `callN` runs the listeners of an event, with a bounded nesting of calls. `checkBody` is CheckBindingReactivity. The log records what happened, with the calls of \[\[Get\]\] and \[\[Set\]\].

**Theorems.** `run_inv` is an invariant of every page that operations reach, for any nesting bound, programs and conversions.

- `after_attributes`, `attributes_first`, `set_up`: [[ref:bind.runtime.after-attributes]]. `spread_bound_wins`, `spread_again`, `visit_idle`: [[ref:bind.runtime.spread]]. `after_blockers`, `settle_eq`, `get_var`: [[ref:bind.runtime.after-blockers]].
- `fire_untracked`, `fire_within`, `fire_effect`: [[ref:bind.runtime.set-untracked]]. `handler_order`, `handler_sees`: [[ref:bind.runtime.handler-order-direct]].
- `checked_iff`, `check_made`, `check_first`, `warn_once`, `check_warns`, `check_again`, `read_plain`, `read_proxy`: [[ref:bind.dev.non-reactive]].

**Simplifications.**

- `bind:this` is set up with the other bindings and does not call its getter; its removal is not modelled ([[ref:sec-bindthis]]). The directives of a component element are only checked.
- A binding also waits for the steps that the attributes of its element need, and an event attribute for those of the bindings. The form reset, step 2.d of BindValue, input types other than number-like ones, and groups, selects and files are not part of this model.
- The conversion of a property does not depend on the type of the element. A property that a state proxy does not have has no source. Blocks and their destruction are not modelled: `path` only lists what encloses an element.
- A flush runs the render effects in creation order, then the user effects, for at most 20 rounds.

## Boundaries on the client: content, properties and which boundary takes an exception {#sec-annex-d-render-boundary-client}

`SvelteRender/Pkg16SpecialElements11*.lean` model [[ref:sec-svelte-boundary-client]] with [[ref:sec-handleerror]] and [[ref:sec-invokeerrorboundary]].

**Definitions.** `Tm` is a template as written and `lower` resolves the properties of its boundaries ([[ref:sec-svelte-boundary-static-semantics]]). `mkN` creates an instance; `stepN` walks over it in tree order in one phase: the template effects, blocks and `$effect.pre` of a flush, its user effects, a boundary task, or code outside the rendering process. An exception is `up x` (for the next enclosing able boundary), `to n x` (for the boundary that HandleError found around the owner of a derived) or `out x` (for no boundary). Deriveds are lazy (`touch`), and a reaction is checked before it runs (`dirty`, `react`). `settle` is Flush, `run` a mount and operations after it, `srvN` server rendering. The command `boundary` runs these definitions.

**Theorems.** `content_in_place`: without an exception that a boundary takes, a program behaves as the one with each boundary replaced by its content ([[ref:svelte-boundary.content]]). `snippet_failed`, `snippet_pending`, `snippet_failed_server`, `snippet_pending_server`, `snippet_not_content`, `snippet_wins`: a direct child snippet gives the property, whatever the attribute is ([[ref:svelte-boundary.snippet-props]], [[ref:svelte-boundary.snippet-wins]]). `pending_sync`: outside async mode the `pending` properties make no difference ([[ref:svelte-boundary.pending-sync]]). `able_create`, `able_update` ([[ref:svelte-boundary.able]]). `catch_render`, `catch_update`, `pending_update`, `pending_create`, `catch_effect`, `catch_pre_create`, `catch_pre_update`: an exception at any depth of the content is taken by the innermost able boundary ([[ref:svelte-boundary.catch.render]], [[ref:svelte-boundary.catch.update]], [[ref:svelte-boundary.catch.effect]]); `mount_handled`, `step_handled`: so is every exception of a run, or it leaves the operation ([[ref:svelte-boundary.nested]], [[ref:svelte-boundary.no-handler]]). `outside_check`, `outside_route`, `outside_not_handled`, `outside_taken`, `outside_uncaught`, `outside_flush`, `outside_known_dirty`, `outside_owner` ([[ref:svelte-boundary.catch.update-outside-derived]]). `no_handler_keeps`, `no_handler_update`, `CutL.doc`: what a page and its document are after an exception that left a flush ([[ref:svelte-boundary.no-handler-update]]). `not_caught`, `not_caught_unchanged` ([[ref:svelte-boundary.not-caught]]). `Pkg16SpecialElements11Examples.lean` shows that the hypotheses can hold.

**Tests.** `node tools/lean-packages/16-special-elements-11.js` writes the 38 tests of `tests/suite/90-formal-pkg-16-special-elements-11`. In some of them an `#if` block of the model is written as an each block over a list of one or no items, a key block or a `<svelte:element>`, and an expression as `{@html}`.

**Simplifications.** Effects, scripts, handlers and callbacks do not write state; the expressions of properties read only sources and do not throw, and content is not created again when they change ([[ref:sec-annex-e]] leaves this open). There are no teardowns, `reset`, forks, hydration or `transformError` on the client. The only blocks are `#if` and components without props. The nodes of a snippet are created in the scope of the boundary. An await expression never settles. A reaction ends when a boundary takes the exception of a derived that it reads; in the runtime it goes on with `undefined`. The model ends after an exception that leaves a flush. Boundary tasks run before the effects of the flush after a mount ([[ref:sec-flush]] leaves the order open). The flush has a bound on its rounds (`stuck`). Numbers of nodes, boundaries, deriveds and timers come from counters.

## `let:` directives, `$$slots` and snippets in slots {#sec-annex-d-lean-pkg-91-annex-b-legacy-12}

`SvelteRender/Pkg91AnnexBLegacy12*.lean` models [[ref:sec-let-directive-runtime]], [[ref:sec-legacy-dollar-slots]] and [[ref:sec-legacy-slots-interop]], on the client and on the server. It uses the expressions, scopes and evaluation of the package 10-template-tags-06.

Definitions:

- `Pat` is a binding pattern, and `dest` its BindingInitialization: an expression whose value is the list of the names with their values. A default value reads the names before it in the pattern, and a read of a later one throws (`within`). `bindLets` and `bindParams` bind the names of `let:` directives and of snippet parameters, each to a derived that destructures the present value.
- `Bd` is what a name of a scope is bound to: a value, a snippet with the scope that it closes over, or the function that throws `invalid_default_snippet`.
- `Up` is what a component instance has received. `Up.fill` is the slot map, `propBd` a prop with the rules for `children`, and `slotsObj` the value of `$$slots`.
- `resolve` gives the head of a node and the fragments below it, each in its scope. RenderSlotElement ([[ref:sec-renderslotelement]]) is its case for a slot element.
- `mL`, `mN`, `mPs` instantiate, `uL`, `uN`, `uPs` are a flush, and `sL`, `sN`, `sPs` the server. `Reach` are the states after a mount and any number of assignments and flushes.
- `Takes` says which part of a value a pattern gives to a name, with the values that its default values read, and `Fits` when a value has the shape of the pattern. `LetRead` says with these that a name has the right value, and that it has a value. `CompAt` and `SlotAt` are a component element and a slot element of a run with their instances; `Avail` says that a name is available in a fragment, at every depth, with a certain value.

Theorems:

- `mount_spec`, `flush_spec`, `reach_shows`: every reachable state shows the present values. `compAt_exists`, `slotAt_exists`: every component element and slot element that is shown has an instance.
- `slot_element`: what a slot element shows in a reachable state.
- `let_default`, `let_rename`, `let_destructure`, `let_named_slot`, `let_named_element`, `let_named_fragment`, `let_slotted_component`: the requirements of `let:` directives. `nested_look`: the names in the content of a component element.
- `let_children_invalid`, `render_throws`, `invalid_passed`: the `children` prop with `let:` directives.
- `slots_value`, `children_attribute`, `children_attribute_shown`, `created_kid`, `slots_runes`: `$$slots`.
- `interop_snippet`, `attribute_fills_nothing`, `interop_children`: snippets in slots, and slot content as a snippet.
- `server`: the server output is the document after the mount, or both throw the same exception.

The executable `svelte-model slot-lets` runs these definitions; `tools/lean-packages/91-annex-b-legacy-12.js` generates the tests.

Simplifications:

- A snippet is passed by name: an attribute whose value is an identifier. Any other expression sees only that a snippet is truthy.
- Snippet blocks occur at the top of a template and as children of a component element. They close over the scope of the script or of the component element, and do not refer to snippets beside them.
- A pattern has no computed keys. Its default values do not read names of other `let:` directives of the same start tag, whose scope is implementation-defined, or of other parameters of the same snippet; a parameter has no default value of its own.
- `svelte:element` is not in the model.
- The slot props object that a snippet gets is computed as a whole, so a slot prop that throws makes every read of it throw.
- If a slot has both content and a snippet block of its name, the content fills it ([[ref:sec-legacy-slots-interop]], `content_wins`). The generated tests do not cover it; `91-legacy/slot-interop-snippet-and-content` does.
- An exception in the value of a `children` attribute counts as falsy for `$$slots`; the component that reads the prop gets the exception.
- Comments are dropped. Each blocks have no key, index or else fragment. A regular element has no spread attribute. White space text is kept as it is in the source; the tests compare modulo white space.
- The mode of a component has no effect in the model. Hydration is not in the model; the tests run it.

## White space {#sec-annex-d-render-whitespace}

`SvelteRender/Pkg02Markup12*.lean` and `SvelteSSR/Pkg02Markup12*.lean` prove the requirements of [[ref:sec-whitespace]]. `svelte-model whitespace` lowers a program once and prints, for each step, the DOM after the mount or the update, the HTML of the server output and the DOM that it is parsed into, and the hydration of the first server output.

**Definitions.** `Below` relates a template to each of its fragments at any depth, with the nodes that enclose it, its context and its parent. `progCo` lowers the components with the compile options, and `Frag` is a fragment of a component of such a program. `cleaned` is CleanFragmentNodes of the fragment in its context, and `placed` its nodes that render in place. `keeps` (white space is preserved), `strips` (white-space-only texts are removed) and `inPre` are conditions on the enclosing nodes. `Renders` says that the program has the fragment, at its place, as the lowering of `cleaned`. `Pieces` relates nodes to DOM nodes: a run of texts and expression tags is one `Text` node. `Both` and `BothL` relate them to the server output too. `Value` is what a text becomes between its neighbours.

**Theorems.**

- `every_fragment`: no fragment is left out, whatever encloses it. `frag_ctx`: its context is that of the enclosing nodes. `laid_dom` and `text_dom`: the texts of the DOM of every instance are those of `cleaned`.
- `clean_text`: the value of each text after CleanFragmentNodes, from its neighbours. `clean_last`, `clean_preserved` and `clean_newline`: the end of a fragment and steps 2 and 7.
- `trim_edges` ([[ref:markup.whitespace.trim-edges]]), `collapse_between`, `collapse_blank` and `collapse_comment` ([[ref:markup.whitespace.collapse-between]]; the last two are about white space only next to one expression tag, and about white space on both sides of a comment), `interior` ([[ref:markup.whitespace.interior]]), `removable`, `strips_svg` and `strips_html` ([[ref:markup.whitespace.removable]]), `svg_text` ([[ref:markup.whitespace.svg-text]]), `pre_kept` ([[ref:markup.whitespace.pre]]), `pre_newline` ([[ref:markup.whitespace.pre-newline]]), `pre_newline_value` ([[ref:markup.whitespace.pre-newline-value]]), `preserve_option` and `preserve_component` ([[ref:markup.whitespace.preserve-option]]).
- `server` and `laid_server` ([[ref:markup.whitespace.server]]): the DOM of an instance and the server output of a fragment have the same texts. `hydrates`: hydration adopts every node of the server output. `pre_value_server` ([[ref:markup.whitespace.pre-newline-value]]): the server output has a second line feed before the one of the value, and the HTML parser gives the content back.

**Simplifications.** White space that two or more comments separate can stay as two spaces, since step 5 collapses each text node on its own; the reference does the same. Comments are not preserved (`preserveComments`), and a `title` element in `svelte:head` is no fragment here. The content of a component that has only white space and comments is not passed, so it is no fragment unless white space is preserved. `svelte:head` is outside of `text` elements, and an if block has a branch. The content of a `textarea` with expression tags is its value ([[ref:html.textarea.dynamic-content]]) and is described here only as the nodes that the lowering gives. `hydrates` and the last part of `pre_value_server` need a server output that the parser of the model covers; its element names leave out `p`, `textarea`, `select` and the table elements among others, for which `server` still holds. The tests drop the line feed after the start tag of `textarea` themselves, since the serialization of the model writes an extra one only for `pre`.

## Declaration tags {#sec-annex-d-render-pkg-10-template-tags-12}

The modules `SvelteRender/Pkg10TemplateTags12*.lean` (package 10-template-tags-12) are about declaration tags at run time ([[ref:sec-declaration-tag-runtime]]). Expressions and patterns are those of package 09-control-flow-06. The subcommand `declaration-tags` runs the definitions on the abstract syntax of a component.

**Definitions.**

- `Store`: a cell for each declarator of each instance of a fragment: not initialized, a variable (a signal or not), or a derived with the reads of its last run; and the log of the runs of initializers. `get`: a read ([[ref:sec-get]]).
- `Dcl`, `Dcl.prog`: a declarator, and the evaluation of its initializer and its pattern. `declare`: EvaluateConstTags ([[ref:sec-evaluateconsttags]]) with EvaluateDeclarationTag; `legacyOrder`: LegacyTagOrder ([[ref:sec-legacytagorder]]).
- `Nd`, `In`, `upN`: templates with texts, elements, buttons, if blocks and each blocks; the creation and the update of their instances. `click`: an event handler that assigns, and the flush. `Reach` are the states after any clicks, `Sub` the instances of fragments in them.
- `Now`: the current value of a binding, without the store of the deriveds.

**Theorems.** They hold for every template, every scope and every reachable state.

- `const_order`, `const_order_runes`, `const_order_legacy`, `legacy_keeps_tags`, `reads_preceding` ([[ref:decl.const-order]]).
- `evaluate_once`, `evaluated_at_creation`, `plain_keeps_value` ([[ref:decl.evaluate-once]]); `instance_kept_or_new`: a click keeps the cells of the instances that stay, and new instances have new cells ([[ref:decl.evaluate-once]], [[ref:decl.state]]).
- `before_use`, `nodes_use`, `nested_use`: the bindings in all nodes of the fragment, at every position and depth ([[ref:decl.before-use]]).
- `let_plain`, `let_plain_value` ([[ref:decl.let-plain]]); `state_shown`, `state_assigned`, `state_own` ([[ref:decl.state]]); `derived_shown`, `derived_shown_unique`, `derived_read` ([[ref:decl.derived]]).
- `destructuring`, `destructuring_derived` ([[ref:decl.destructuring]]); `tdz`, `tdz_later`, `tdz_derived`, `tdz_through`, `no_tdz` ([[ref:decl.tdz]]).
- `Pkg10TemplateTags12Examples.lean`: the hypotheses can be satisfied together.

**Simplifications.**

- The nodes are texts, elements without attributes, buttons, if blocks and each blocks.
- There are no closures other than event handlers, and no `$state` proxies; a handler is a list of assignments. Deriveds are not assigned.
- Every text has its own effect. The reference updates the texts of a fragment together, so a text of a `let` binding without a rune can show a new value when another text of the fragment is updated.
- Each blocks have no key. A `$derived` declarator with a pattern is one derived.
- Where const tags are evaluated lazily, the read of a later const tag gives its value instead of an unspecified one.

## Namespaces {#sec-annex-d-render-namespaces}

`SvelteRender/Pkg02Markup13*.lean` prove the requirements of [[ref:sec-namespaces]] on the client. `svelte-model namespaces` prints, for the mount and each update, the DOM with the namespaces, the layout that the HTML parser gives it, and its elements and texts in document order.

**Definitions.** `Nearest`, `Enclosed`, `Restricted`, `SvgByAncestry`, `IsSvgElement` and `IsMathMLElement` state [[ref:sec-namespace-classification]] as relations on the nodes that enclose an element. `compile` is the program of the command, and `Frag` a fragment of one of its components at any depth, with the nodes that enclose it. `reachL` lists the nodes that the walk of [[ref:sec-inferfragmentnamespace]] step 2.b reaches, `Counts` says as what an element counts in it, and `Undecided` that no element decides the namespace; a text is blank there if `String.prototype.trim` leaves nothing of it. `InferNs` states all steps of [[ref:sec-inferfragmentnamespace]] as a relation on the template, and `ElementNs` [[ref:sec-elementnamespace]]. `Creates` says that every instance of the fragment, after a mount and after every update, has one DOM element for the element, in the given namespace, between the DOM nodes of the nodes before and after it, with its content. `OutsideOf` is the definition of an element outside foreign content ([[ref:sec-namespace-foreign-breakout]]), and `parseL` the layout that the HTML parser gives a DOM with such elements.

**Theorems.**

- `cls_svg`, `cls_mathml` and `cls_html`: the lowering classifies elements as the relations do. `svg_names` ([[ref:ns.svg-names]]), `svg_a_title` ([[ref:ns.svg-a-title]]), `svg_a_children` ([[ref:ns.svg-a-children]]), `mathml_names` ([[ref:ns.mathml-names]]).
- `infer_ns`: the lowering computes `InferNs`, for every fragment at any depth. `infer_unique`: it has at most one result. `root_params` and `step_params`: its inputs, the inherited namespace and the static namespace of a `svelte:element`.
- `leaves_eq` and `walk_eq`: the walk of the lowering is that of `reachL`. `root_inferred` and `branch_inferred` ([[ref:ns.root-inferred]]), `ns_option` and `block_inherits` ([[ref:ns.option]]).
- `creates` and `element_created` ([[ref:ns.element]]), `svg_root_element` ([[ref:ns.svg-root-element]]), `nested_foreign` ([[ref:ns.nested-foreign]]), `children_svg` ([[ref:ns.children-svg]]), `children_mathml` ([[ref:ns.children-mathml]]), `foreign_object` ([[ref:ns.foreign-object]]), `children_html` ([[ref:ns.children-html]]). An `svg` element in an `annotation-xml` element is an SVG element (second part of `nested_foreign`), which `children_mathml` and `children_layout` except.
- `orderL_parse`: the parser layout has the same nodes in the same document order. `outside_html` and `foreign_breakout` ([[ref:ns.foreign-breakout]]): an element outside foreign content is an HTML element there. `inside_stays` and `children_layout`: the other children keep the namespace of the parent in both layouts. `breakout_render` ([[ref:ns.foreign-breakout.render]]).

**Simplifications.** `compile` rejects a template of more than 100000 nodes, whose walk the lowering would cut off, and a regular element with the name of a special element. It also rejects content of `svelte:head` that has only SVG or only MathML elements: the lowering takes the namespace of this fragment as HTML, while [[ref:sec-inferfragmentnamespace]] and the reference give SVG or MathML. For content of `svelte:head` without an element it is HTML too, instead of the inherited namespace, which only white space depends on; `infer_ns` leaves this case out. `parseL` models only the rules for foreign content: implied end tags, tables, void elements and the parsing of attributes are left out. A `font` element whose `color`, `face` and `size` attributes are all dynamic and absent in a state does not close foreign content in that state (`Unset`).

## `on` of `svelte/events` {#sec-annex-d-lean-pkg-21-stdlib-motion-13}

`SvelteRender/Pkg21StdlibMotion13*.lean` models `on` ([[ref:sec-svelte-events]]) in programs whose handlers add and remove listeners, abort signals and dispatch events while an event is dispatched. It extends the listeners, event paths and delegated handlers of the packages 12-events-01 and 12-events-02.

**Definitions.**

- `W` is the world: the document, the event targets that are not nodes, the calls of `on` (`Reg`), the aborted signals, ActiveReaction and ActiveEffect, the effects with their dependencies, and the trace of all calls (`Obs`). `Act` is a statement of user code and `Prog` gives each function its statements and what it does to the event.
- `addEventListener`, `removeEventListener`, `abort`: the operations of the DOM with the options `capture`, `once`, `passive` and `signal`. `on` and `off`: AddManagedListener ([[ref:sec-addmanagedlistener]]) and the function that it returns.
- `wdispatch`: the dispatch of the DOM. A target invokes the listeners that it has when the event comes to it, except those removed in the meantime (`present`). `wddel` is DispatchDelegated ([[ref:sec-dispatchdelegated]]). `disp` bounds the depth of nested dispatches; the theorems hold for every bound.
- `wstep`: a step of a program, and `WReach` the worlds that programs reach.

**Theorems.**

- `run_static`: the calls of a dispatch are those of `Pkg12Events01.dispatch` with the listeners that were still there at their turn.
- `reach_inv`: the invariant of the listeners and of the trace (`LInv`, `TInv`).
- `on_adds`, `on_called`, `on_called_exact`, `on_called_other` and `on_call` ([[ref:lib.events.on.listener]]).
- `on_remove` and `removed_during` ([[ref:lib.events.on.remove]]).
- `on_order` and `on_order_called` ([[ref:lib.events.on.order]]): no delegated handler of an inner node is called after the listener, and, unless propagation was stopped before, those that are not disabled have been called before it (not for the document and the Window, nor across a closed shadow root).
- `on_stop`, `on_stop_only` and `on_stop_excepted` ([[ref:lib.events.on.stop]]): the rule, the only case in which a listener is called all the same, and that it is called then.
- `on_once`, `on_signal`, `on_signal_aborted` and `on_passive` ([[ref:lib.events.on.options]]).
- `on_untracked`, `on_context`, `dispatch_reads` and `effect_reads` ([[ref:lib.events.on.untracked]]).

**Simplifications.**

- `on` adds its listener at once. The delay for pointer, touch and wheel types ([[ref:event.managed.pointer-timing]]) is modelled by the package 12-events-05.
- User code is a list of statements without conditions. A function does the same at each call, calls `preventDefault()` and stops propagation after its statements, and throws last.
- `on_called_exact` leaves open three dispatches: propagation is stopped (the theorems of [[ref:lib.events.on.stop]] are about them), a delegated handler throws, or the listener is removed; in the last case it says that the listener is not called and that no target has it afterwards, not which function removed it.
- The only reactions that run are effects. `on_context` holds for any ActiveReaction, but a dispatch while a derived is computed is not a step of a program.
- An effect runs when it is created and again after each assignment to one of its dependencies. Handlers do not assign to signals, and effects have no teardown functions and are not destroyed.
- The slots of the event are empty at the start of each dispatch: an Event object is dispatched once.

**Command.** `svelte-model events-on` runs a program; `tools/lean-packages/21-stdlib-motion-13.js` generates `tests/suite/90-formal-pkg-21-stdlib-motion-13` from its output.

## Values of form controls from attributes {#sec-annex-d-render-pkg-02-14}

`Pkg02Markup14.lean` and `Pkg02Markup14{Select,Rules,Default,Kept,Area,Rich,Command,Examples,Axioms}.lean`; command `form-controls`; generator `tools/lean-packages/02-markup-14.js`.

**Definitions.** The options, the selectedness algorithms of HTML, `selectOptions` and `applyDefault` are those of [[ref:sec-annex-d-render-pkg-11-06]]. A `SelT` is a `select` of the template: attributes and spread attributes in source order (`Item`), and options that are a function of the state. `mountSel` creates it, `updateSel` applies an update (options, `multiple`, default value, value), and `observe` is the microtask after the options have changed; `mount`, `flush`, `tick`, `Step` and `after` are the page. An `AreaT` is a `textarea`; `lower` says what its content or `value` attribute gives, and `mountArea`, `updateArea` and `aafter` are its machine. An `RNode` is a node of rich content; `isRich` is the definition of [[ref:html.customizable-select.rich]], in which expression tags, blank texts and nodes that render nothing are not rich; `parseL` is what the HTML parser of a host with or without support keeps, `createL` a client mount and `hydL` hydration. `srun` adds a `selectedcontent` element to the page of a `select`.

**Theorems.** On every page that a mount and a run reach: `option_value` ([[ref:html.option.value]]), `option_implicit` ([[ref:html.option.implicit-value]]), `select_initial`, `select_updated`, `select_undefined`, `select_options` and `select_always` ([[ref:html.select.value]], [[ref:html.select.value-update]], [[ref:html.select.multiple-value]], [[ref:html.select.spread]]), `no_value` ([[ref:html.select.spread]]), `multiple_nullish_initial` and `multiple_nullish` ([[ref:html.select.multiple-nullish]]), `multiple_invalid_initial` and `multiple_invalid` ([[ref:html.select.multiple-invalid]]), `multiple_same`, `multiple_initial` and `multiple_later` ([[ref:html.select.multiple-dynamic]]), and `default_marks`, `default_initial`, `default_change`, `default_reset`, `default_inserted`, `default_inserted_multiple` and `default_not_inserted` ([[ref:html.select.default-value]]). For templates in which the attributes occur together: `multiple_nullish_flush`, `multiple_invalid_flush`, `multiple_change`, `select_options_undefined` ([[ref:html.select.value-update]]), `inserted_selected` ([[ref:html.select.spread]]), `default_marks_flush`, `default_initial_single` and `default_initial_multiple` ([[ref:html.select.default-value]]). `dom_attrs`: neither `value` nor `defaultValue` is a DOM attribute. `area_static`, `area_dynamic`, `area_dynamic_value`, `area_value`, `area_changed` and `area_nullish` are the clauses of [[ref:sec-textarea-value]]. `rich_created` and `rich_hydrated` ([[ref:html.customizable-select.rich]]) and `selected_clone` and `selected_plain` ([[ref:html.customizable-select.selectedcontent]]) hold for every content.

**Simplifications.** Each control is a machine of its own. The values of the executable have neither NaN nor -0 and no proxies; `same` and `includes` stand for the comparison of the underlying values, and a mutation of an array that is the value is not modelled. At the mount and after options were inserted or moved, the host runs its selectedness algorithm once, on all options; before that, an inserted option that is selected deselects the options that were there (`arrive`). A change of `multiple` also applies the default value again, which is implementation-defined ([[ref:html.select.default-value]]). The options with a text-only `value` attribute do not follow later option changes (implementation-defined). A property that disappears from a spread attribute counts as null. A reset sets the attributes of HTML only; bindings are in [[ref:sec-annex-d-render-pkg-11-06]]. Rich content has no hydration markers, adjacent texts are not merged, and its updates are not modelled.

## Listeners of media elements over updates and destruction {#sec-annex-d-lean-pkg-12-events-08}

The modules `SvelteRender/Pkg12Events08*.lean` (package 12-events-08) state [[ref:event.attach.teardown-media]] for every way in which a media element or special element gets a managed listener: event attributes written on an element, handlers of spread attributes, those that a later update adds, and those of a `svelte:element`. The document and the dispatch are those of [[ref:sec-annex-d-lean-pkg-12-events-01]]. `svelte-model event-teardown` runs the definitions below; `tools/lean-packages/12-events-08.js` generates `90-formal-pkg-12-events-08` from it.

**Definitions.**

- `Attrs` are the event attributes of an element: `plain`, attached when the element is created ([[ref:sec-attacheventattribute]]), or `merged`, a merged object that is any function of the state ([[ref:sec-event-spread]]). `applyKey` is ApplySpreadEventHandler ([[ref:sec-applyspreadeventhandler]]), and `applyAttrs` performs it for every key of the old and the new object. A listener calls the value of its attribute that was applied last (`M.cur`).
- `Tm` is a template: elements with their tag and with actions that dispatch events or add listeners with `on`, special elements, blocks, an expression that throws, a place where the server-rendered HTML differs. A block has a list of keys that is a function of the state, and the content of each key; `Tm.ifb`, `Tm.keyed`, `Tm.each`, `Tm.dynamic` (`svelte:element`) and `Tm.comp` (a component) are blocks.
- `World` is a page with its mounted components, each a tree of live effects (`Live`). `stepW` performs `mount`, `hydrate`, `unmount`, a write of a state variable, a microtask checkpoint, a Flush, a dispatch, `on` and its removal. `build` instantiates, `upd` applies changed objects and reconciles the keys of the blocks, `destroy` is DestroyEffect ([[ref:sec-destroyeffect]]). `Reach dl n W`: operations lead to `W`.
- A unit (`It`) is a live element or special element with its node, the attributes applied last, the listeners that it holds, and the blocks around it with their keys. `What.tear` says whether the requirement names it. `Req m r`: the listener `r` is requested and not removed, on its node or still to be added ([[ref:event.managed.pointer-timing]]).
- `GoneFrom dl n W u`: after any operations that follow the page `W`, the unit `u` is not live, none of its listeners is requested, and no dispatch since `W` has called one.

**Theorems.** They hold for every page that a program can reach and every `dl`.

- `step_good`: every operation keeps the invariant `Inv`: of the managed listeners that the requirement names, exactly those that a live unit holds are requested, and a unit holds one for a name exactly when the value applied last is not nullish and the name is not handled by event delegation.
- `teardown_media` ([[ref:event.attach.teardown-media]]): a unit that is live, and is not after some operations, is gone from then on (`GoneFrom`). `gone` states it for every unit that was created. `calls_while_live`: no dispatch at all, also not one of an action in the Flush that destroys the unit, calls a listener of a unit that is not live.
- `teardown_all`: the same without the mark that the model puts on the listeners named by the requirement: no managed listener of any event attribute of the unit is requested or called. The invariant for it is `Loose`: an operation requests a listener without the mark only for a unit that is neither a media element nor a special element.
- `holds_listeners`, `listeners_current`: the listeners of a live unit; after a completed Flush they are those of the values in the present state, so an update has added and removed them.
- `flush_destroys`: when a Flush, or the microtask checkpoint that performs one, begins and the key of an item around a unit is not among the present keys of its block, the unit is gone from then on. Nothing is assumed about the end of the Flush: it may run out of fuel, an update may throw, and a handler may bring the key back (`round_keys`).
- `block_destroys`, `if_destroys`, `tag_destroys`, `unmount_destroys`, `failed_mount`: a unit is destroyed when the key of an item around it is gone after a Flush (`flush_quiet`), when the condition of an if block or the tag of a `svelte:element` changed, by `unmount`, and by a `mount` or `hydrate` that throws.

**Tests.** The tests `defect-spread-teardown` and `defect-dynamic-teardown` dispatch events on destroyed media elements with spread attributes and of `svelte:element`; the reference fails them ([[ref:sec-annex-f-teardown-media-spread]]). The other tests dispatch on such elements only while they are live.

**Simplifications.** The state variables are Booleans; the value of an event attribute of an element without spread attributes is one function for the whole life of the element, not an expression that every event evaluates ([[ref:event.handler.reevaluated]]); a merged object is a function of them that has no effect and does not throw, and its values are functions, undefined or null. A handler stops propagation and writes state variables; it does not flush or dispatch, so the listeners do not change during a dispatch. The order in which the items of a block are in the document is not modelled. Outros are not modelled: an outro delays the destruction of a block, and the theorems speak about the time after the destruction. Bindings are in [[ref:sec-annex-d-lean-pkg-12-events-05]]. An update that throws ends the program of the model. The listeners of elements that are not media elements stay when the element is destroyed, as the specification allows.

## Transition runs of destroyed content {#sec-annex-d-render-transition-stop}

`Pkg13Transitions11*.lean` of SvelteRender (package 13-transitions-11) prove [[ref:transition.stop]] for the machine of [[ref:sec-annex-d-render-transition-log]]. StopTransitions is `stopRuns` (`MotionUnits.lean`): it performs AbortRun for every run that has been created for the manager, as [[ref:sec-stoptransitions]] says, and not only for [[IntroRun]] and [[OutroRun]] as svelte 5.59.2 does ([[ref:sec-annex-f-stop-waiting-reversal]]). The subcommand `transition-stop` adds to the output of `transition-reversal` the runs in progress that the destruction of their content aborts, with whether their manager held them, and can end with `unmount`.

**Definitions.** `mL l` are the transition managers of the content `l`, with all its units, shown or being removed. Content is destroyed when its managers are not in `mL S.u.tree` any more. `Gone u m` says that the manager `m` does not exist any more and that all runs of `m` are aborted and apply no styles. `Si S S'` says that an operation gives no aborted run an entry in the log; `K r m u` that the run `r` is aborted and can only be the [[OutroRun]] of `m`.

**Theorems.**

- `stop_gone`, `destroyL_stops`, `destroyU_stops`: in every state, reachable or not, StopTransitions and the destruction of content ([[ref:sec-destroyeffect]]) abort every run of its transitions. `sweep_stops` and `failCheck_stops`: this happens to all content that a finished outro ([[ref:sec-outros]]) or a failed boundary ([[ref:transition.fn.error]]) takes out of the tree.
- `ch_updL`, `reach_cv`, `exists_iff`: an update loses no content; in every reachable state a manager exists if and only if it is in the content.
- `stop`: when the content of a run is not in a reachable state any more, the run is aborted, and after any further flushes and animation frames it gives no property a value and its log is the same: there is no call of `tick` or `css` of any kind and no transition event. If it had not finished, the log never has the `tick` for its end or an end event. `stop_replaced`: the same for a run that a waiting run was to replace. `stop_later`: the same for content that is destroyed between two states; it does not come back.
- `stop_sweep`, `stop_failed`, `settle_silent`, `frame_silent`: this holds from the moment of the destruction. The microtasks that are left and the runs that are due later in the same flush or frame do nothing with these runs.
- `stop_destroyed`: let any content be destroyed in a reachable state, and any other content be there afterwards. Then the runs of the destroyed content are aborted, and in every state after further flushes and frames they have done nothing. `stop_unmount`: this for `unmount`, which destroys all content (`unmount S`), so every transition run that exists is aborted.

**Simplifications.** Those of [[ref:sec-annex-d-render-transition-log]]: `<svelte:element>` keeps its tag, so for the element that it replaces only `stop_destroyed` holds, from the end of a flush on; content that is loaded later is not shown, and user code that `tick`, `css` and event handlers run does not change the state. `unmount` is not a step of `Reach`: nothing is said about content that is mounted again. Its option `outro` is not modeled.

The generated tests are `90-formal-pkg-13-transitions-11`. In three of them (`defect-*`) a run that a waiting run was to replace is in progress when its content is destroyed; they are expected failures of the reference. In `unmount*` and `defect-unmount` the component is unmounted. All tests pass when the `stop` of the reference aborts every animation that the manager has created, and they fail when it aborts none, only one of the two, or both later.

## `let:` directives in runes mode {#sec-annex-d-lean-pkg-91-annex-b-legacy-17}

`SvelteRender/Pkg91AnnexBLegacy17*.lean` models [[ref:legacy.let.runes-mode]]. The model of the package 91-annex-b-legacy-12 evaluates every expression in every flush, and the mode of a component plays no part in it. This package has an implementation with signals, in which the mode matters, and proves that it shows the same.

Definitions:

- `Eqs` is the equality of values: IsStrictlyEqual, which compares only the identity of objects, and `inner`, whether two values are the same state proxy with other properties. `Eqs.equals` is StrictEquals in runes mode and SafeEquals ([[ref:sec-safeequals]]) in legacy mode.
- `mark` puts the mode of a component into the scope of its template, and `runesScope` reads it.
- `bndCh`, `envCh` and `rdCh` say whether a signal, a name or an expression has changed since the last flush: a derived is evaluated only if something that it read has changed, and has then changed if its equality tells the results apart.
- `cL`, `cN`, `cPs` are the flush: a node is evaluated again if it is dirty (`nodeCh`), or if the implementation does it anyway (`again`, any set of instances). `step` is a group of assignments and a flush, and `Runs` are the states that are reached.
- `Intact` says that no derived of a component in runes mode in a scope of the document holds an object, other than a state proxy, that was mutated in place since the last flush. What the content shows after such a mutation is implementation-defined ([[ref:sec-let-directive-runtime]]).

Theorems:

- `bnd_keep`, `env_keep`, `ex_keep`: what has not changed, by the equality of its mode, has the same value.
- `flush_same`, `runs_step`: the flush gives the same instances and state as the evaluation of every expression, or the same exception. `runs_reach`: so every state is one of the package 12.
- `mark_mode`, `place_mode`, `content_mode`: a template and the slot content written in it have the mode of the component. `let_signal`: when the signal of a directive has changed, in both modes. `let_mode`: for a directive with a name anywhere in the template of a component, this is decided by the equality of the mode of this component, whatever renders the content.
- `runs_let_default`, `runs_let_rename`, `runs_let_destructure`, `runs_let_named_element`, `runs_let_named_fragment`, `runs_let_slotted_component`, `runs_let_children_invalid`: the requirements of `let:` directives for this implementation, in every mode.
- `Cmd.compile_mode`: a component that the command runs has no compile error, and the mode that DetermineComponentMode gives its source text. That a `let:` directive adds no warning is `let_adds` of the package 91-annex-b-legacy-01.

The executable `svelte-model let-modes` runs these definitions; `tools/lean-packages/91-annex-b-legacy-17.js` generates the tests.

Simplifications, besides those of the package 12:

- A write of an object to a state cell is always a change, also in runes mode, where one of the same object is not.
- The derived of a directive with a pattern compares the value of each name. The reference compares the object that holds them, a new one each time, so it updates in more cases.
- A parameter of a snippet that is an identifier is modelled as a derived; in the reference it is a getter.
- In the executable, values have no identity: every object counts as another one, so `Intact` holds in every run, and a mutation is written as the assignment of an object.
- In a marked legacy component a template expression also depends on names that its evaluation did not read ([[ref:legacy.template.coarse]]). Such effects are among those that run without being dirty (`again`).

## Svelte modules: the semantics of the compiled code (package 00-front-21) {#sec-annex-d-render-pkg-front-21}

`SvelteRender/Pkg00Front21*.lean` say that the compilation of a Svelte module keeps its semantics, for the whole syntax of ECMAScript 2025 modules ([[ref:conformance.compiler.module]]). Acceptance is that of [[ref:sec-annex-d-static-pkg-front-14]]. The command `pkg-00-front-21` compiles the modules of a program and runs the output.

**Definitions.**

- `J` is the syntax tree of ECMAScript, with the forms that compiled code adds. `toEs` gives the tree that the static rules read, so acceptance and semantics speak of one tree.
- `Tr V` is the behavior of code: the operations it performs, in order and with their arguments, and what follows each completion of each operation. An operation (`Op`) is one of ECMA-262, or a function of the runtime (`Op.rt`). A function is given to the engine with its behavior.
- `ev` is the evaluation of a tree by the rules of this document, given the answers of the static semantics (`Info`). With the answers `Info.js` no name has a rune, and `ev` is the evaluation of ECMAScript with calls of the runtime. `infoOf` computes the answers from the static models.
- `comp` is the compilation of a tree. It is defined without `ev`.
- `TJ` is `J` with the syntax of TypeScript, and `strip` removes the types from it ([[ref:sec-typescript-erasure]]). It keeps everything else, also what the static rules do not read, such as the operators. `TMod` is a `.svelte.ts` module.
- `Mod` is a module, `Rec` its module record, with the import attributes of its requests, and `evMod` its linking and evaluation. `Mod.compile` rejects the module or gives the record of the output.

**Theorems.**

- `ev_comp`: for every tree, all answers, every environment and every bound of the loops, the compiled tree has as ECMAScript the behavior that the source has by the rules of this document. `compD_ok`, `compEl_ok`, `compDP_ok` and `compDE_ok` say it for the patterns of a derived.
- `call_private`, `tag_private` ([[ref:state.field.private-receiver]]): in a call `o.#x(...)` or `o.#x?.(...)` and in a tagged template with the tag `o.#x`, the object is evaluated once and is the `this` value of the call, for a field with or without a rune, in the source and in the compiled code.
- `module_compiles`: a module is accepted if and only if no rule rejects it, and the output of an accepted module has the behavior of the module, for every type of values.
- `ts_module_compiles`: a `.svelte.ts` module without a construct of [[ref:sec-typescript-early-errors]] has a module without types, and `module_compiles` holds for it. `strip_none`: a module with such a construct has none. `strip_source`, `strip_toEs`: what the static rules read of the module without types is the erasure of [[ref:sec-annex-d-static-pkg-front-14]].
- `infoOf_kind`, `infoOf_free`, `esRune_toEs`, `esInit_toEs`: the answers are those of the static semantics, for the names, the free names, the rune calls and the initializers. `infoOf_unchecked`: in production mode and on the server, no operator, console call, assignment or `await` has a check of development mode ([[ref:state.dev.production]]).

**Simplifications.**

- The parser is an oracle. The operations of ECMA-262 (operators, [[Get]] and [[Set]], calls, iterators, promises, the built-in objects) and the functions of the runtime are parameters. The theorems hold for every engine and every runtime. They say which function of the runtime is called, when and with which arguments; what it does is the subject of Annex D.1, and no theorem connects the two.
- Two choices are among implementation-defined behaviors, and no test observes them: an anonymous function or class in a rune call has the empty name, and all iterations of a `for` statement whose head declares a state variable share one source ([[ref:sec-annex-e-04-state-list]]).
- A loop runs at most `n` times, for every `n`; a behavior that reaches the bound ends with `stuck`.
- Which nodes a `svelte-ignore` comment covers is given with the tree. The generated tests have no such comment. They have no call of a private state field either, and no state variable in the head of a `for` statement or in a `case` of a `switch` statement, where the reference violates this document ([[ref:sec-annex-f-private-field-call-receiver]], [[ref:sec-annex-f-state-for-init]]).
- The runtime is told of each `await` in development mode (`RtOp.tracked`, `RtOp.resumed`, `RtOp.trackedIter`); when it warns ([[ref:async.warn.reactivity-loss]]) is not in this model.
- `Pkg00Front21Host.lean` is an interpreter of behaviors for the generated tests. No theorem speaks of it. It has the built-in functions that the tests use, no async generators, and a state proxy copies the object when it is made. The command answers `error` for a missing operation; a missing built-in function or global is undefined, so such a program throws in the model, and the comparison with the reference fails.
- The compiled code is not that of the reference; the tests compare what the programs do. Formatting, comments and source maps are not in the model.
