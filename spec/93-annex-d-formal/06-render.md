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
| `SvelteRender/MotionExamples.lean` | `#guard` checks of the machine: reversal, local and global intros and outros, `in:` and `out:`, delays, `flip` |
| `SvelteRender/MotionCommand.lean` | the subcommand `motion` ([[ref:sec-annex-d-render-motion-executable]]) |
| `SvelteRender/AxiomsMotion.lean` | the axiom audit of the theorems of `MotionRun.lean`, `MotionProofs.lean`, `MotionInvariants.lean` and `MotionLib.lean` |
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

White space follows CleanFragmentNodes ([[ref:sec-cleanfragmentnodes]]) for the cases the generated programs use; see [[ref:sec-annex-d-render-simplifications]]. The pseudo-elements of the special elements are placed after the `@const` tags and snippets of their fragment; they are not in place ([[ref:sec-cleanfragmentnodes]] step 1), and `stripL` removes them from the DOM of the fragment ([[ref:sec-annex-d-render-events]]). Lowering rejects `bind:value` on an element other than `input` and `textarea` and `bind:checked` on an element other than an `input` whose `type` attribute is the static text `checkbox` (`bind_invalid_target`, [[ref:bind.target.valid-elements]], [[ref:bind.target.checked-type]]; `svelte:element` counts as its own element name). Spread attributes, `bind:value` on `select` and on an `input` whose `type` is dynamic, `number` or `range`, bindings other than `bind:value` and `bind:checked` (and every binding of `svelte:window`, `svelte:document` and `svelte:body`), `on:` and `let:` (on elements and on components; the other directives are compile errors on components), an `xmlns` attribute of `svelte:element` whose value is an expression, the attributes of `svelte:boundary`, and `svelte:options` and the other special elements make lowering fail with an error, except that `svelte:options`, `svelte:fragment` and the legacy special elements are not rendered in place and are dropped. An attachment on a component is dropped: it is passed as a Symbol-keyed prop, which a component without rest props never reads.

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
- **Lowering.** That `lower` agrees with the static steps of the specification (white space, namespaces, the classification of attributes) is not proved.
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
- **Special elements.** `svelte:window`, `svelte:document` and `svelte:body` contribute their event attributes only (no bindings, actions or attachments), with their listeners in the order of creation of the special elements; `svelte:head` contributes its content, placed in document order of the `svelte:head` elements (not in the order of [[ref:sec-svelte-head-order]] when it differs), and the canonical DOM leaves out its title elements, whose texts give the `title`; a title element assigns `document.title` when its title text changes, not when the values it reads change without changing it (one of the behaviors that [[ref:svelte-head.title.client-unchanged]] allows; the reference also assigns it in the second case, so the generated programs avoid it); how the content is inserted into `document.head` relative to other nodes, its hydration, and `svelte:options` are not modelled.
- **Attributes.** Every attribute is a content attribute with a String value; properties (such as `value` of inputs), non-String values other than those of `data-` and `aria-` attributes, and custom elements are not modelled. For `svelte:element`, the attributes are applied as for an element with a spread attribute: every value is evaluated first, so an attribute without a value is `true`, and a `class` value is converted with ToClassValue also when it is quoted; the other steps of ApplySpreadAttributes (properties, `$$` names, boolean attributes) are outside the model like the corresponding cases of regular elements.
- **Inline style.** The `style` attribute is parsed with a simple `;` and `:` split, without CSS comments, strings or escapes.
- **Template expressions are pure.** An assignment in a template expression is a model error, and the heap after an evaluation is discarded.
- **Fine-grained effects.** `update` evaluates every expression of the instance again; with `effCtx` each evaluation returns the output of the effect that evaluates it at its last run, so `dom_after_flush_current` covers the runtime's fine-grained updates when every evaluated expression has a served effect. The effects are given by a wiring that is a hypothesis, and that coverage is the hypothesis `hok` ([[ref:sec-annex-d-render-not-proved]]): the model does not build the effect tree of a template (in the examples every effect is at the top level of the graph, also the render effect inside an `#if` branch), and how often an expression is evaluated is not modelled.
- **Render tags** call a snippet named by an identifier; other callees (member expressions, conditional callees, snippets as values) are outside the model. The branch slots of [[ref:sec-annex-d-render-components]] model a render tag whose callee selects one of several snippets, for the instances it creates and destroys.
- **Components** are resolved by name at lowering; dynamic components, rest props, `$bindable`, and props that change their identity are not modelled. A prop is the value of its attribute in the parent's scope, or the value of its fallback expression when the attribute is absent or its value is undefined, evaluated in an empty scope at every update (the memoization of [[ref:props.fallback.memo]] and the laziness of [[ref:props.fallback.lazy]] are not observable for pure fallback expressions). Dynamic components, context, the lifecycle functions, `mount` and `unmount` are modelled apart from `render` by the instance tree of [[ref:sec-annex-d-render-components]], and `$bindable` by a small model there.
- **Snippets** close over the scope of the fragment that declares them, after its `@const` tags.
- **Await blocks** observe the settlement of a thenable through the environment (`Env.settled`), not through the microtask queue, and `update` keeps the then clause when the value is in the same state: for a new thenable that has settled, the spec first shows the pending fragment ([[ref:await.pending]]) and then creates the then clause anew ([[ref:await.fulfilled]]), so the model keeps nodes that the runtime recreates. The tiny oracle has no thenables, so the generated tests use non-thenable values only.
- **HTML tags** are raw strings; their nodes are not parsed, and the executable handles plain text only ([[ref:sec-annex-d-render-executable]]). When the new value is strictly equal to the old one, the model keeps the identity of the nodes and recomputes their String from the value; the specification leaves the DOM unchanged. The two differ only for a value whose String changes while it stays the same value, which the model's pure, heap-free evaluation excludes.
- **Namespaces and white space** are approximations of [[ref:sec-elementnamespace]] and [[ref:sec-cleanfragmentnodes]] for the programs of the generator. Lowering implements steps 1, 3 and 5 of CleanFragmentNodes and preserves white space inside `pre` and `textarea`; it does not remove the leading line feed of step 7, does not read the compile options `preserveWhitespace` and `preserveComments`, computes `removable` from the parent element only (so the fragments of blocks inside SVG, and the descendants of an SVG `text` element, are not distinguished), and takes the namespace of an element from `svg`, `math` and `foreignObject` only. The static namespace of a `svelte:element` is that of a text `xmlns` attribute, or else the namespace of its fragment as computed for regular elements (so the `namespace` compile option inside components and snippets is not read); its element is created in the namespace of ElementCreationNamespace, whose step 1 (an `xmlns` expression) is outside the model.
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
theorem reverse_intro_to_outro_dur (c : Config F) (p s : F) (hp : 0 ≤ p) :
    (startTiming c 0 p s).dur = c.duration * p
theorem reverse_outro_to_intro_dur (c : Config F) (p s : F) (hp : p ≤ 1) :
    (startTiming c 1 p s).dur = c.duration * (1 - p)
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

(`decr_cancelled`, `resumeBranch_cancels`, `frame_cancelled`, `setVar_cancelled` and the preservation lemmas `*_cancelled` for each function of the machine complete them. `lastEnd_ge`, `lastEnd_mem` and `outroEnd_reversed` are lemmas on times only: the latest of the end times is not earlier than each and is one of them, and an outro that reverses an intro at progress `p` ends `duration` × `p` after its request and delay; that the machine removes the branch at that time is not proved.) About animations and the library: `animate_run`, `animate_unchanged` and `animate_resumed` unfold `animates`, which restates the selection of AnimateEachUpdate for one item ([[ref:animate.run]], [[ref:animate.run.unchanged]], [[ref:animate.run.resumed]]); `fix_restores` is the arithmetic of the fixing translation and `animation_full` is `startTiming` with `t1` = 0, so the each block, its measuring and its layout are not covered by proofs; `flip` is a FLIP transform (at progress 0 the element, laid out in its new box, covers its old box, whatever the transform origin, when one CSS pixel of the element is to.width / clientWidth pixels of the rectangles, which for an element without transformed ancestors means that its clientWidth is its layout width; at progress 1 the transform is the identity); the functions of `svelte/transition` give the natural state of the element at progress 1 and the start state at 0 (`transitions_natural`, `transitions_start`, `fade_monotone`); `crossfade` pairs a node that leaves with `send` and a node that enters with `receive` under the same key, in either order of the deferred configurations, and starts each at the box of the other:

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
- **Animations.** The selection, measuring, fixing and timing of AnimateEachUpdate are not proved about an each block: the theorems about `animates`, `fix_restores` and `animation_full` restate definitions.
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

Four files of `SvelteRender` model what [[ref:sec-annex-d-render-simplifications]] leaves out of `render` for chapters 11, 12, 14 and 16: the dispatch of one event through native, managed and delegated listeners, the two-way binding laws, `bind:this`, component prop bindings, bindings of server-rendered inputs at hydration, and the order and lifecycle of `use:` and `{@attach}`. They are separate models: they do not change `render`, `mount` or `update`, and the theorems of the earlier clauses do not use them. Every value of JavaScript is a parameter `V`; what the definitions need of it (strict equality, SameValue, SameValueZero, ToBoolean, ToString, the conversion of a number input, the `includes` test of a checkbox group) is an oracle structure `BOracle`, and the laws the theorems need of the oracle are hypotheses (`BLaws`), not axioms. The executable's oracle satisfies them (`oracle_laws`). The theorems use only `propext`, `Classical.choice` and `Quot.sound` (`SvelteRender/AxiomsBindEvents.lean`).

| File | Content |
|---|---|
| `SvelteRender/BindEventsDispatch.lean` | listeners `Lis` (native, managed, delegation root), path nodes `DNode`, `domDispatch` (capture phase, then target and bubble phase, with DispatchDelegated at each root), and the dispatch theorems |
| `SvelteRender/BindEventsBindings.lean` | `BOracle`, `BLaws`, binding accessors (`Accessors`, `placeAcc`, `memberAcc`, `propAcc`), `TwoWay` bindings with `setup` and `step`, the bindings `textValue`, `numberValue`, `checked`, `content`, `radioGroup`, `checkboxGroup`, `selectSingle`, read-only bindings, `bind:this` (`thisRun`, `thisDestroy`) and hydration of `bind:value` and `bind:checked` |
| `SvelteRender/BindEventsDirectives.lean` | ApplyAttachment (`attachStep`, `attachRun`), ApplyAction (`actionRun`), effect trees `ETree` with their tree order and teardown order, templates with directives `DTree`, `applyOrder` and `destroyOrder` |
| `SvelteRender/BindEventsCommand.lean` | the values `JV` of the generated tests, their oracle with `oracle_laws`, and the subcommand `bind-events` ([[ref:sec-annex-d-render-bindings-events-executable]]) |
| `SvelteRender/AxiomsBindEvents.lean` | the axiom audit of the theorems of the four files |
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

`attachRun` runs ApplyAttachment ([[ref:sec-applyattachment]]) over events: a new value of the attachment expression, a re-run of the attachment's effect, the destruction of the element. `attach_same` (a strictly equal function is not applied again, [[ref:attach.same]]), `attach_change` (the cleanup of the old function runs before the new one, [[ref:attach.change]]) and `attach_to_falsy` ([[ref:attach.to-falsy]]) hold; when every call returns a function, `attach_alternates` states that the calls and cleanups of a run alternate, each call cleaned up before the next one and nothing left after the destruction of the element, and `attach_balanced` that a run ending with the destruction has as many cleanups as calls. `actionRun` runs ApplyAction ([[ref:sec-applyaction]]): `action_called_once`, `action_first_update`, `action_update_iff` (update is called for a new parameter exactly when it is present and the parameter is not SafeEquals to the last one passed, [[ref:use.update.comparison]]) and `action_destroy_last`.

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

The post-order comes from the algorithms, not from the definition of the flush: `inst_post` proves that the deferred effects of InstantiateComponent step 4.c are placed after those of the template, so that the tree order of the effects is the post-order of the instances. After any run, the effect tree has the shape that the instantiation with the current keys gives, whatever the history (`reach_shape`), and every user effect has run (`reach_ran`). In any reachable state, `unmount` removes the DOM first and then runs exactly the teardowns of the current instances (each `onDestroy` callback, each function returned by an `onMount` callback, each `$effect` teardown) once, in post-order ([[ref:lifecycle.ondestroy]], [[ref:lifecycle.onmount.cleanup]], [[ref:lifecycle.ondestroy.order]], [[ref:lifecycle.ondestroy.after-removal]], [[ref:component.unmount]]):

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
- **Modelling assumptions of the encoding.** Some requirements hold because of how the model encodes programs, not by a proof: [[ref:context.parent.render-tree]] and snippets passed as values (`Tmpl` has no snippets and no place where they are declared: the generator writes a snippet that a parent declares and a child renders as a slot of the child); [[ref:lifecycle.onmount.untracked]] (`flush_once`: the modelled user effects read no signal); [[ref:component.mount.effects-deferred]] (`inst_no_run`: scripts create user effects and never run them); [[ref:snippet.raw.not-reactive]] (updates are not inputs of the raw snippet model); [[ref:context.create]] (`created_ne_user`, by the type of keys); [[ref:context.mount-option]] in its clause that `setContext` does not modify the given Map (maps are immutable values in the model); [[ref:context.outside]] and [[ref:lifecycle.outside]] (`outside_throws`, by `rfl`). The generated tests check the first against the reference implementation (snippets declared by a parent component and rendered by a child), and the second and third only for callbacks that read no state.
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
