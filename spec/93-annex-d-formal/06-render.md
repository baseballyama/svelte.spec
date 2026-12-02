---
id: sec-annex-d-render
title: Lean model of client rendering
---

The library `SvelteRender` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models the runtime semantics of components on the client, as chapters 02 and 09 to 16 describe them: text and expression tags, elements with their attributes and directives, `#if`, `#each`, `#key` and `#await` blocks, snippets and render tags, `@const` and `@html` tags, components, `svelte:element` and `svelte:boundary`. It gives two semantics of a template and proves that they agree:

- a **denotational** semantics, `render`, that maps a fragment and a scope to a DOM forest: what InstantiateFragment ([[ref:sec-instantiatefragment]]) produces, as a pure function of the values in scope;
- an **operational** semantics, `mount` and `update`, that builds an instance (the block effects with the DOM nodes they own) and then runs the block and render effects of that instance again in a new scope, keeping, updating, creating and destroying DOM nodes as the algorithms of those chapters do, with keyed reconciliation of `#each` blocks.

The main theorem is that an update of an instance in which no `svelte:boundary` shows its `failed` snippet gives the DOM that `render` gives for the fragment in the new scope; others state which DOM nodes an update keeps and which ones it creates. What these theorems establish, and what they do not, is stated in [[ref:sec-annex-d-render-theorems]] and [[ref:sec-annex-d-render-not-proved]]. An executable, `svelte-model render`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-render-files}

| File | Content |
|---|---|
| `SvelteRender/Basic.lean` | the core language `RNode`, programs `Prog`, scopes, `RCtx`, the abstract DOM `Tree`, instances `Inst`, `view`, `healthy`, `ownIds` |
| `SvelteRender/Attrs.lean` | attribute values, ClassTokenSet, the inline style, the scope of a fragment, each keys, snippet and prop scopes |
| `SvelteRender/Semantics.lean` | `render`, `mount`, `update`, `reuse` |
| `SvelteRender/WF.lean` | well-formed instances: `WF`, `WFs`, `WFItems` |
| `SvelteRender/Theorems.lean` | `mount_view` and the lemmas on `Except` |
| `SvelteRender/UpdateProofs.lean` | `update_view` |
| `SvelteRender/Identity.lean` | what an update keeps: `uList_ownIds`, `each_keyed_reuse`, `if_same_branch_keeps`, `key_same_keeps` |
| `SvelteRender/WFProofs.lean` | `mount_wf`, `update_wf`, `update_after_mount` |
| `SvelteRender/Fresh.lean` | what an update creates: `mount_gen`, `update_gen`, `key_change_new`, `if_switch_new`, `each_keyed_new`, `dyn_change_new`, `html_same_keeps`, `html_change_new`; runs of the model: `Reach`, `reach_wf`, `reach_gen`, `reach_fresh`, `reach_view` |
| `SvelteRender/Oracle.lean` | `ctxOf`: the `RCtx` of a runtime oracle `JsOracle` |
| `SvelteRender/Tiny.lean` | the tiny expression language and its oracle ([[ref:sec-annex-d-render-tiny]]) |
| `SvelteRender/Lower.lean` | lowering of `SvelteCore` syntax to the core language ([[ref:sec-annex-d-render-core]]) |
| `SvelteRender/Command.lean` | the subcommand `render` and the canonical DOM ([[ref:sec-annex-d-render-executable]]) |
| `SvelteRender/Examples.lean` | `#guard` checks of the tiny oracle, of `render` on a keyed each block, of prop fallbacks, of `svelte:element` and of HTML tags |
| `SvelteRender/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-tests.js` | the test generator ([[ref:sec-annex-d-render-tests]]) |
| `tests/suite/90-formal-render/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. `SvelteRender` adds nothing to `SvelteCore`.

## Core language {#sec-annex-d-render-core}

The template of a component (`SvelteCore.Fragment`) is lowered to the core language `RNode`, which keeps what the client runtime needs and leaves JavaScript as opaque fragments (`SvelteCore.Js`). Lowering performs the static steps that the runtime algorithms assume:

| Source | Core language | Clauses |
|---|---|---|
| text and expression tags | a text run `text` of texts and expressions | [[ref:sec-cleanfragmentnodes]], [[ref:sec-expression-tag-runtime]] |
| `{@html e}` | `html e` | [[ref:sec-html-tag]] |
| regular element | `element ns tag attrs children`, with its namespace | [[ref:sec-elementnamespace]], [[ref:sec-childnamespace]] |
| `class`, `style`, other attributes, event attributes | `classAttr`, `styleAttr`, `attr`, `event` | [[ref:sec-attribute-runtime-client]], [[ref:sec-class-attribute]], [[ref:sec-event-attributes-syntax]] |
| `class:` and `style:` directives | `classDir`, `styleDir` | [[ref:sec-class-directive-runtime]], [[ref:sec-style-directive-runtime]] |
| `transition:`, `in:`, `out:`, `animate:`, `use:`, attachments | dropped ([[ref:sec-annex-d-render-simplifications]]) | |
| `#if`, `#each`, `#key`, `#await` | `ifb`, `each`, `key`, `await` (`:else if` as a nested `ifb`) | chapter 12 |
| `#snippet` | `snippet name sid`, the body in the snippet table of `Prog` | [[ref:sec-snippet-block-syntax]] |
| `{@render f(args)}`, `{@render f?.(args)}` | `render f args optional` | [[ref:sec-render-tag]] |
| `{@const p = e}` | `constTag p e` | [[ref:sec-const-tag]] |
| component element | `comp name props snippets` (snippet props and `children`) | [[ref:sec-components]] |
| `svelte:element` | `dynamic ns this attrs children`, with its static namespace | [[ref:sec-svelte-element]], [[ref:sec-svelteelementnamespace]] |
| `svelte:boundary` | `boundary failed children` | [[ref:sec-svelte-boundary]] |

White space follows CleanFragmentNodes ([[ref:sec-cleanfragmentnodes]]) for the cases the generated programs use; see [[ref:sec-annex-d-render-simplifications]]. Spread attributes, `bind:`, `on:` and `let:` (on elements and on components; the other directives are compile errors on components), an `xmlns` attribute of `svelte:element` whose value is an expression, the attributes of `svelte:boundary`, and `svelte:head`, `svelte:window`, `svelte:document`, `svelte:body`, `svelte:options` and other special elements make lowering fail with an error. An attachment on a component is dropped: it is passed as a Symbol-keyed prop, which a component without rest props never reads.

## Abstract DOM and instances {#sec-annex-d-render-dom}

**DOM.** A `Tree V` is a text node, raw HTML (the string of an HTML tag), or an element with a namespace, a tag name, its element data `EData` and its children. `EData` holds the content attributes (name and String value), the class token set ([[ref:sec-classtokenset]]) or none, the inline style declarations (name, value, `!important`) or none, and the event listeners (name and value), which are not otherwise interpreted. Two DOMs are observably equivalent when their canonical forms are equal ([[ref:sec-annex-d-render-executable]]); `render` and `view` produce `Tree` values, and the theorems state equality of these values, which implies observable equivalence.

**Instances.** An `Inst V` is the tree of block effects of a mounted fragment, with the DOM nodes each one owns: `text id s` and `elem id ns tag d children` own a DOM node with identity `id`; `raw id v s` is the content of an HTML tag, inserted for the value `v`; `ifb taken c`, `each items fbOn fb` with `item key c`, `key k c`, `await branch c`, `call sid c` (a render tag), `comp c`, `dyn tag c` (`svelte:element`) and `boundary failed c` are the block effects of chapters 12 to 16 with the state they keep (the branch, the items with their keys, the key value, the settled branch, the error of a failed boundary). `Inst.view` is the DOM of an instance. A `NodeId` is a pair of the generation (the number of the `mount` or `update` call that created the node) and a path. A text node or an element keeps its identity exactly while the model keeps the effect that owns it; the nodes of an HTML tag keep theirs while the effect is kept and the value stays strictly equal ([[ref:html-tag.update]]). `Inst.ownIds` are the identities of the text nodes and elements that an instance owns directly (outside nested blocks, render tags, components, `svelte:element` and HTML tags), and `Inst.ids` the identities of all its nodes.

## JavaScript {#sec-annex-d-render-javascript}

JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). Rendering uses it only through the record `RCtx V` of abstract operations, which every definition and theorem takes as a parameter `C`: `eval` (evaluate a fragment in a template scope), `text` (the String of a value for a text node, empty for nullish), `truthy`, `nullish`, `string?`, `list` (EachCollectionToList, [[ref:sec-eachcollectiontolist]]), `bind` and `bindParams` (BindingInitialization of a context pattern or a snippet parameter list), `sameValueZero`, `strictEq` (IsStrictlyEqual), `isUndefined`, `classOf` (ToClassAttribute and ToClassValue, [[ref:sec-toclassattribute]], [[ref:sec-toclassvalue]]), `awaitState` (IsThenable, [[ref:sec-isthenable]], and the settlement of a thenable), `index`, `ofString`, `true_`, `undefined`, and the values thrown for a duplicate key and passed as `reset`. An evaluation either returns a value or ends with `Err.js v` (a thrown value, which boundaries catch) or `Err.model m` (a construct outside the model).

`ctxOf O E` (`SvelteRender/Oracle.lean`) builds an `RCtx` from any runtime oracle `O : JsOracle V H` of `SvelteCore` and an environment `E` (a heap and the settlement of thenables): free references of a fragment resolve to the bindings of the template scope ([[ref:sec-resolvebinding]]), and assignments, global references and host objects are model errors. The oracle is a parameter, never an axiom, so every theorem holds for every oracle and every environment.

### The tiny oracle {#sec-annex-d-render-tiny}

`SvelteRender/Tiny.lean` defines one concrete `JsOracle`: a small expression language with a tokenizer, a parser and an evaluator. It is used by the executable and the generated tests, not by the theorems. Its values are integers, strings, booleans, `null`, `undefined`, arrays and objects (without identity: two of them are never SameValue, so a `#key` block or a keyed `#each` block whose key is an array or an object recreates its content at every update, where the runtime keeps it while the same object is the key; the generator only uses keys that are integers, strings and booleans). Its expressions are literals, array and object literals, identifiers, member access, `.length`, the operators `+ - * % ! === !== < > <= >= && || ??`, conditional expressions, and the call `Array.from`; its patterns are identifiers, array and object patterns and default values. For these values the evaluator follows ECMA-262 (ToBoolean, ToString of integers and arrays, strict equality, string concatenation, SameValueZero); everything else throws or is a model error.

## Semantics {#sec-annex-d-render-semantics}

All three functions are defined in `SvelteRender/Semantics.lean` by structural recursion on the core language, inside a recursion on a bound `fuel` for the bodies of components and snippets.

- `render P C fuel sc ns : R V (List (Tree V))` computes the scope of the fragment (`fragScope`: `@const` tags in order, then the snippets of the fragment, which close over that scope, [[ref:sec-template-declarations]]), and then the DOM of each node: the text of a text run; an element with its attributes (`attrsOf`: [[ref:sec-attribute-runtime-client]], with ClassTokenSet and the inline style of [[ref:sec-class-directive-runtime]] and [[ref:sec-style-directive-runtime]]) and children; the branch of an `#if` block that the test selects; the items of an `#each` block in the scope of each item (context, index), or its fallback when the list is empty, and the exception for a duplicate key ([[ref:sec-createeachblock]]); the body of a `#key` block; the pending, then or catch branch of an `#await` block by the state of the value ([[ref:sec-createawaitblock]]); the body of a snippet in the scope of its closure and parameters ([[ref:sec-render-tag]]); the body of a component in the scope of its props, where a prop whose attribute is absent or undefined takes its fallback value ([[ref:sec-components]], [[ref:props.fallback.undefined]]); an element whose tag is the value of `this`, or nothing for a falsy value, created in the namespace of ElementCreationNamespace ([[ref:sec-elementcreationnamespace]]) with its attributes applied as for an element with a spread attribute ([[ref:sec-createdynamicelement]], [[ref:sec-applyspreadattributes]]); and for a boundary, the content, or when it throws, the `failed` snippet with the error and `reset`, or the error itself without one ([[ref:sec-createboundary]]).
- `mount P C g fuel p sc ns : R V (List (Inst V))` builds the instance that the same steps create, with node identities of generation `g` and path `p`.
- `update P C g fuel p sc ns is : R V (List (Inst V))` runs the effects of the instance `is` again in the scope `sc`: text nodes and elements are kept, their text and data recomputed; the nodes of an HTML tag are kept when the new value is strictly equal to the old one and created again otherwise; an `#if` block keeps its branch while the test selects the same branch and creates the other one otherwise; an `#each` block builds the new list of items, each one reusing the content of the item with a SameValueZero key (keyed, [[ref:sec-createeachblock]]) or at the same position (unkeyed), and creating the others, with the fallback when the list is empty; a `#key` block keeps its content while the key is SameValueZero and creates it again otherwise; an `#await` block keeps its branch for a value in the same state; `svelte:element` keeps the element while the tag is the same; components and render tags update their content; a boundary that has not failed updates its content, and switches to the `failed` snippet when that throws, while a failed boundary stays failed and updates the `failed` snippet.

## Theorems {#sec-annex-d-render-theorems}

Every theorem is checked by the kernel and listed in `SvelteRender/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. `lake env leanchecker --fresh SvelteRender` replays every declaration of the library and of its imports in the kernel. (`lake env leanchecker` without arguments checks only the root package `SvelteReactivity`; with Lean 4.36.0, `leanchecker` without `--fresh` on several modules at once often stops with a segmentation fault while it loads the imports, as described in [[ref:sec-annex-d-static]], and succeeds on each module alone.) The theorems hold for every program `P`, every `RCtx` `C`, and so for every JavaScript oracle.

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

The hypotheses are satisfiable (`mount_wf`, and the examples of `SvelteRender/Examples.lean`). What `update_view` establishes is that the reconciliation of the model (kept and recreated branches, keyed and unkeyed items, kept elements and text nodes) does not depend on the history of the instance: an update that re-evaluates every expression gives the same DOM as a mount from scratch. It does not show that the runtime's fine-grained updates, which re-run only the effects whose dependencies changed, reach that DOM: that needs complete dependency tracking, which is assumed ([[ref:sec-annex-d-render-simplifications]]) and not linked to the reactivity model of [[ref:sec-annex-d-lean]]. Like `mount_view`, it cannot detect a deviation from the specification in the functions that `render` and `update` share; the generated tests check those against the reference implementation.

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

**Transitions.** Transitions, animations, actions and attachments are dropped by lowering, so they cannot change `render`, `mount` or `update`: the theorems describe the DOM after every transition has completed (an outroing node is not part of it). This is a statement about the model, not a theorem.

The other theorems are lemmas: the rules of `Except.map` (`E.*`), `viewL_append`, `viewL_eq_flatten`, `mapR_indexed_view`, `mapR_length`, `mapR_getElem`, `mapR_forall`, `indexed_getElem`, `lookupKey_wf`, `lookupKey_wfs`, `itemAt_wf`, `itemAt_wfs`, `reuse_wf`, `reuse_wfs`, `mapR_items_wf`, `mem_idsL`, `newIds_idsL`, `freshOr_idsL`, `freshOr_of_new`, `freshOr_mono`, `lookupKey_sub`, `itemAt_sub`, `reuse_sub`, and the mutual inductions `mList_view`, `mNode_view`, `uList_view`, `uNode_view`, `mList_wf`, `mNode_wf`, `uList_wf`, `uNode_wf`, `uNode_ownIds`, `mList_gen`, `mNode_gen`, `uList_gen`, `uNode_gen`.

### Not proved {#sec-annex-d-render-not-proved}

- **Fine-grained effects.** That the runtime, which re-runs only the effects whose dependencies changed, gives the DOM of an update that re-evaluates every expression is assumed, not proved ([[ref:sec-annex-d-render-simplifications]]).
- **The shared functions.** That `attrsOf`, `textRun`, `fragScope`, `itemScope`, `snippetScope` and `propScope` follow the clauses they cite is not proved; `render`, `mount` and `update` share them, so the theorems do not test them. The generated tests check them against the reference implementation.
- **Failed boundaries.** `update_view` and `reach_view` assume that no boundary of the instance has failed (`healthy`). A failed boundary keeps its `failed` snippet until `reset` is called ([[ref:sec-createboundary]]), which depends on the history of the instance, not on the current scope, so the DOM after the update is not a function of the scope. The generated tests check such updates against the executable instead.
- **Unkeyed each blocks.** That an unkeyed each block updates in place the item at the same position is how `update` is defined (`reuse`), but not stated as a separate theorem.
- **Uniqueness of identities.** That two distinct nodes of one instance have distinct identities is not proved. That a created node is not a node of the instance before the update is proved for runs (`reach_fresh`); the tests check both against the reference runtime.
- **Lowering.** That `lower` agrees with the static steps of the specification (white space, namespaces, the classification of attributes) is not proved.
- **The tiny oracle.** That the tiny oracle agrees with ECMA-262 on its subset is not proved; the generated tests sample it.
- **Server rendering and hydration** are not part of this model.

## The executable {#sec-annex-d-render-executable}

`svelte-model render` ([[ref:sec-annex-d-core-executable]]) reads one object, or an array of objects, with the fields `main` (the name of the root component), `components` (each with `name`, `props` with optional default expressions, and `fragment`, a `SvelteCore.Fragment`), `steps` (for each step, the names of the root scope and the expression texts of their values) and an optional `fuel` (default 64). It evaluates expressions with the tiny oracle, mounts step 0 with generation 0, updates the instance for each later step with the next generation, and writes for each step `html` (the canonical DOM of the instance), `rendered` (the canonical DOM of `render` in the step's scope), `elements` (the identity of each element, in document order, as `generation:path`) and `texts` (for each element of `elements`, the identity of its content when that is a single text run or a single HTML tag, otherwise null), or `error`.

The canonical DOM merges adjacent text nodes, drops empty ones, sorts attributes by name, writes `class` as its sorted distinct tokens and `style` as its sorted declarations, and prefixes the tags of SVG and MathML elements, so that what the specification leaves implementation-defined (attribute order, class order, the text of the style attribute) does not show. A `class` attribute without tokens is written `class=""`: the model has one only for a `class` attribute without a value on an element without `class:` directives ([[ref:attr.class.static-empty]]); an empty `style` attribute is omitted. The markup of an HTML tag is written as the text that the HTML parser makes of it, when it is plain text: no `<`, and each `&` either starts one of `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;`, `&#39;` or is followed by a character that cannot start a character reference. For other markup the step is an `error`, since the model does not parse HTML.

## Generated tests {#sec-annex-d-render-tests}

`node tools/gen-lean-tests.js` enumerates small programs of the modelled subset in 16 families (text runs, attributes, `class`, `style`, `#if`, keyed and unkeyed `#each`, `#each` fallbacks, `#key`, `#await` of non-thenables, snippets and render tags, components with props and snippets, `svelte:element`, `svelte:boundary`, `@const`, `@html`, and mixed fragments), each with a list of steps for its state variables. It asks the executable for the expected DOM of every step and writes one test per program into `tests/suite/90-formal-render/` (kind `runtime`, modes `client` and `hydrate`; `client` only when a boundary fails during the mount, or when the server would render an `svg` element with HTML content, which the HTML parser moves out of the `svg` element). The test mounts the component, then for each step sets the state, flushes, and compares the canonical DOM of its `<output>` element with the model's, and checks node identity: an element whose identity the model keeps is the same DOM node, an element the model creates is a new one, and for a kept element whose content is a single text run or HTML tag, its text nodes are the same nodes when the model keeps the identity of that content ([[ref:markup.expression-tag.update]], [[ref:html-tag.update]]) and new nodes when it does not. A program without `class:` directives also compares empty `class` attributes; with directives they are ignored, since whether an empty `class` attribute remains after an update is implementation-defined ([[ref:class.no-attribute]]).

Each test carries one requirement id, chosen among the candidates of its family whose condition the program and its steps satisfy, computed from the values of the steps and the model's output: for example `svelte-boundary.catch.render` only when the boundary fails during the mount, `html-tag.nullish` only when the value is nullish at some step, `each.keyed.order` only when two retained keys change their relative order. A program that exercises none of them is not written. The generator also checks that `html` and `rendered` agree for every step without a failed boundary, which is `update_view` on that program.

Everything is deterministic for a seed (`--seed`, default 1); `--count` is the number of programs per family (default 40; the suite is generated with 30, which gives 480 tests), `--model` the command that runs the model, to which the generator appends `render` (default `formal/lean/.lake/build/bin/svelte-model`), and `--check` compares a fresh generation with the files in place. The tests run with `node tests/harness/run.js suite/90-formal-render`.

## Simplifications {#sec-annex-d-render-simplifications}

- **Transitions, animations, actions and attachments** are ignored: the model describes the DOM once every transition has completed, and actions and attachments do not change it.
- **Bindings and events.** `bind:`, `on:`, `let:` and spread attributes are outside the model. Event attributes are recorded as listeners and never dispatched, so the model has no event handlers that change state.
- **Attributes.** Every attribute is a content attribute with a String value; properties (such as `value` of inputs), non-String values other than those of `data-` and `aria-` attributes, and custom elements are not modelled. For `svelte:element`, the attributes are applied as for an element with a spread attribute: every value is evaluated first, so an attribute without a value is `true`, and a `class` value is converted with ToClassValue also when it is quoted; the other steps of ApplySpreadAttributes (properties, `$$` names, boolean attributes) are outside the model like the corresponding cases of regular elements.
- **Inline style.** The `style` attribute is parsed with a simple `;` and `:` split, without CSS comments, strings or escapes.
- **Template expressions are pure.** An assignment in a template expression is a model error, and the heap after an evaluation is discarded.
- **Fine-grained effects.** An update evaluates every expression of the instance again, where the runtime only runs the effects whose dependencies changed. The model assumes complete dependency tracking: every effect whose value may have changed runs again, so for a pure and deterministic oracle the values, and the DOM, are the same. This assumption is not proved here and not derived from the reactivity model ([[ref:sec-annex-d-render-not-proved]]); how often an expression is evaluated is not modelled.
- **Render tags** call a snippet named by an identifier; other callees are outside the model.
- **Components** are resolved by name at lowering; dynamic components, rest props, `$bindable`, and props that change their identity are not modelled. A prop is the value of its attribute in the parent's scope, or the value of its fallback expression when the attribute is absent or its value is undefined, evaluated in an empty scope at every update (the memoization of [[ref:props.fallback.memo]] and the laziness of [[ref:props.fallback.lazy]] are not observable for pure fallback expressions).
- **Snippets** close over the scope of the fragment that declares them, after its `@const` tags.
- **Await blocks** observe the settlement of a thenable through the environment (`Env.settled`), not through the microtask queue; the tiny oracle has no thenables, so the generated tests use non-thenable values only.
- **HTML tags** are raw strings; their nodes are not parsed, and the executable handles plain text only ([[ref:sec-annex-d-render-executable]]). When the new value is strictly equal to the old one, the model keeps the identity of the nodes and recomputes their String from the value; the specification leaves the DOM unchanged. The two differ only for a value whose String changes while it stays the same value, which the model's pure, heap-free evaluation excludes.
- **Namespaces and white space** are approximations of [[ref:sec-elementnamespace]] and [[ref:sec-cleanfragmentnodes]] for the programs of the generator. Lowering implements steps 1, 3 and 5 of CleanFragmentNodes and preserves white space inside `pre` and `textarea`; it does not remove the leading line feed of step 7, does not read the compile options `preserveWhitespace` and `preserveComments`, computes `removable` from the parent element only (so the fragments of blocks inside SVG, and the descendants of an SVG `text` element, are not distinguished), and takes the namespace of an element from `svg`, `math` and `foreignObject` only. The static namespace of a `svelte:element` is that of a text `xmlns` attribute, or else the namespace of its fragment as computed for regular elements (so the `namespace` compile option inside components and snippets is not read); its element is created in the namespace of ElementCreationNamespace, whose step 1 (an `xmlns` expression) is outside the model.
- **Special elements.** `svelte:head`, `svelte:window`, `svelte:document`, `svelte:body` and `svelte:options` are not modelled.
- **Boundaries.** A failed boundary stays failed until `reset`, which the model never calls; the `pending` snippet, the `onerror` attribute and errors thrown asynchronously are not modelled. Only thrown JavaScript values (`Err.js`) are caught; model errors are not.
- **Identities.** A `NodeId` is a generation and a path; it identifies a node within a run of the model, not a DOM node of an implementation.
- **Recursion bound.** Components and snippets are expanded up to `fuel` levels; a deeper program is a model error.
- **The tiny oracle** has integers only (no fractions, NaN or Infinity), values without identity, and no calls other than `Array.from`.
- **Server rendering and hydration** are not in the model; the generated tests also run in `hydrate` mode, where the reference runtime hydrates server-rendered HTML before the first update.
