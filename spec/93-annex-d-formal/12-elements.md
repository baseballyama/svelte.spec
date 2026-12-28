---
id: sec-annex-d-elements
title: Lean model of custom renderers and custom elements
---

The library `SvelteElements` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models two parts of the client runtime that change where and how a component's content lives:

- **custom renderers** ([[ref:sec-custom-renderers]]): the renderer interface of [[ref:sec-renderer-objects]] as a parameter, its contract as a definition, what the implementation does with a renderer as a renderer-generic program, and the choice between rendering in place and across a crossing ([[ref:sec-crossrenderers]]);
- **custom element hosts** ([[ref:sec-custom-elements]]): the props definition, the observed attributes, the conversions between attribute and prop values, and the state machine of a host under attribute writes, property writes, connections, disconnections, microtasks and flushes, with the reflect effect.

The main theorems are that every renderer that satisfies the contract runs every valid program as the reference node store does, with the same abstract tree at every node of the program, so that any two such renderers agree (**renderer independence**), and laws of attributes, properties and reflection for custom element hosts. What they establish, and what they do not, is stated in [[ref:sec-annex-d-elements-theorems]] and [[ref:sec-annex-d-elements-not-proved]]. An executable, `svelte-model elements`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-elements-files}

| File | Content |
|---|---|
| `SvelteElements/Store.lean` | the node store `Store N V`, its operations, valid calls, abstract trees `ATree` and `Store.view` ([[ref:sec-annex-d-elements-store]]) |
| `SvelteElements/Renderer.lean` | renderers `Renderer V S N`, the contract `Lawful`, programs `Prog`, `exec`, `execRef`, the DOM renderer ([[ref:sec-annex-d-elements-renderers]]) |
| `SvelteElements/Independence.lean` | `domLawful`, the correspondence `Corr`, `exec_corr`, `view_corr`, `renderer_independence`, `same_tree_two`, `same_tree_as_domRenderer` |
| `SvelteElements/Crossing.lean` | `place`, `markerKind`, `teardown` and their theorems ([[ref:sec-annex-d-elements-crossings]]) |
| `SvelteElements/Host.lean` | PropsDefinition, `observed`, PropNameForAttribute, ConvertHostValue, hosts and their operations ([[ref:sec-annex-d-elements-hosts]]) |
| `SvelteElements/HostProofs.lean` | the theorems on hosts |
| `SvelteElements/Concrete.lean` | the concrete values and oracle of the executable, the template language of the renderer tests and its denotation |
| `SvelteElements/Command.lean` | the subcommand `elements` ([[ref:sec-annex-d-elements-executable]]) |
| `SvelteElements/Examples.lean` | `#guard` checks of programs, placements, reflection and denotations |
| `SvelteElements/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-elements-tests.js` | the test generator ([[ref:sec-annex-d-elements-tests]]) |
| `tests/suite/90-formal-elements/` | the generated tests |
| `SvelteElements/Full/*.lean`, `SvelteElements/AxiomsFull.lean` | the extension of [[ref:sec-annex-d-elements-full]]: element classes, upgrades, own assignments, events, slots, custom elements in templates, renderer selection and static semantics, snippets, server rendering, renderer events and exceptions, the subcommand `elements-full` and its axiom audit |
| `tools/gen-lean-elements-full-tests.js`, `tests/suite/90-formal-elements-full/` | its test generator and the generated tests ([[ref:sec-annex-d-elements-full-tests]]) |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models; helpers that model no requirement of their own cite the clause of this annex they belong to. `SvelteElements` imports `SvelteCore` only for the command registry and adds nothing to it; it does not use `SvelteRender`.

## The node store {#sec-annex-d-elements-store}

The table of [[ref:sec-renderer-objects]] describes what each method of a renderer does to "a tree of nodes in which each node has at most one parent, and in which children are ordered". `Store N V` makes this a definition: a map from node handles of a type `N` to records with a kind (fragment, element with its name and its attributes, text with its text, comment with its data), an ordered list of children and an optional parent. `V` is the type of attribute values, which the implementation passes as they are ([[ref:renderer.attr.value-as-is]]). Each method is a function on stores: `alloc` (the four creation methods), `setText`, `setAttribute` (replace in place or append), `removeAttribute`, `insert` (detach the node from its parent, then insert it before the anchor, or at the end), `remove`, and the reads `getNodeType`, `getText`, `getAttribute`, `hasAttribute`, the first and last child, `nextSibling` and the parent.

The "Called with" column of the table is `hasType` and `okInsert`: a valid call of `setText` is on a text node, of `getText` on a text node or a comment, of the attribute methods on an element, of `getFirstChild` and `getLastChild` on an element-or-fragment, of `remove` on any node, and of `insert` with an element-or-fragment as parent, a node that is not a fragment and not the parent as node, and null or a child of the parent other than the node as anchor.

`ATree V` is the abstract tree of a node: a fragment, an element with its name, attributes and children, a text, or a comment. `Store.view st k n` is the tree shown at node `n`, unfolded to depth `k` (a store can contain cycles, so the depth is bounded).

## Renderers, the contract and programs {#sec-annex-d-elements-renderers}

**Renderers.** `Renderer V S N` has the methods of [[ref:sec-renderer-objects]] (other than `addEventListener`, `removeEventListener`, `embed` and `host`) as functions on a state `S`: a creation method returns a handle and a new state, a mutation returns a new state, and a read returns a result. JavaScript is not involved: a renderer is any such structure, and every theorem quantifies over all of them.

**The contract.** `Lawful R` is a proof that `R` behaves as the store in the states that satisfy an invariant: an abstraction `abs : S → Store N V` and an invariant `inv : S → Prop` such that, in every state that satisfies the invariant, for every valid call, a creation returns a handle that is not in the store and adds it with its kind, a mutation changes the abstract store as the store operation does, a read returns what the store operation reads, and the invariant is preserved. This is the contract of [[ref:sec-renderer-objects]] ("The implementation relies on these methods behaving as described"); it says nothing about calls that are not valid. `Lawful R` alone constrains nothing (it exists for every `R`, with an invariant that no state satisfies); every theorem on lawful renderers therefore also assumes a start state that satisfies `L.inv`, and it is the pair that behaves as the store.

**The DOM.** `domRenderer` is the DOM idealized as a renderer (the renderer null of [[ref:sec-custom-renderers-terms]]): its state is a store with natural-number handles and a counter, and every method is the store operation. `domLawful` proves that it satisfies the contract (the invariant is that no handle at or above the counter is used). It is not the DOM path of the implementation: that path clones templates, sets some values as properties and stores attribute values as Strings ([[ref:renderer.attr.value-as-is]] concerns custom renderers only), and does not go through the renderer interface ([[ref:sec-annex-d-elements-not-proved]]).

**Programs.** What the implementation does with a renderer is a `Prog V`: a tree of calls in which a creation binds the next variable, every other call names its nodes by variable, and a read passes its result (a variable, a node type, a text, an attribute value or a Boolean) to a continuation, so the following calls may depend on it. The program never sees handles, only variables: this is [[ref:renderer.interface.operations]] (the implementation calls the methods and reads no other property of the renderer or its nodes). Any sequence of calls that the implementation can make, for a mount, an update, a keyed reorder, a crossing or an unmount, is a program, and its exact shape is implementation-defined ([[ref:sec-renderer-objects]], last paragraph).

`exec R p s env` runs `p` with `R` from state `s`, with the handles of the variables bound so far in `env`. `execRef p B len` runs `p` on the reference store `B`, whose handles are the variables themselves, and fails on the first call that is not valid.

## Crossings {#sec-annex-d-elements-crossings}

`Rd` is a renderer as the implementation compares it: the DOM, or a custom renderer with an identity and whether it has `embed` and `host`. `place current guest` is the choice of step 1 of [[ref:sec-custom-renderer-component-instantiation]] and steps 3 to 5 of [[ref:sec-crossrenderers]]: in place when the renderers are the same, otherwise the guest's `embed`, else the host's `host`, else the error `renderer_cannot_cross`. `markerKind` is the node inserted for a connection without `node` (an empty text in the DOM, a comment in a custom renderer, step 6), and `teardown` the order of step 14. The nodes of a crossing on each side are created and inserted by programs, one per renderer, so the theorems on programs apply to each side.

## Custom element hosts {#sec-annex-d-elements-hosts}

**Definitions.** `propsDefinition` is PropsDefinition ([[ref:sec-props-definition]]), with the Boolean type inferred for a configured prop without type whose name is bound to a Boolean literal (the generator gives these names). `observed` is `observedAttributes`, `propNameForAttr` PropNameForAttribute ([[ref:sec-propnameforattribute]]), `toProp`, `coerce` and `toAttr` the three directions of ConvertHostValue ([[ref:sec-converthostvalue]]); `toAttr` also performs the conversion of the attribute write (ToString, or removal for undefined and null, step v of [[ref:sec-createreflecteffect]]).

**Values.** JavaScript values are the type `V` of the oracle `CE.Oracle V`: undefined, null, Booleans, Strings, the test for Booleans, undefined and nullish values, ToNumber of a String, ToString, JSON.parse and JSON.stringify (each of which may throw, as `Except V`), `sameValue`, StrictEquals ([[ref:sec-strictequals]]), the equality of the derived through which the instance reads a declared prop, and `safeEq`, SafeEquals ([[ref:sec-safeequals]]), the equality of the sources of the props record.

**Hosts.** A `Host V` holds the attributes of the element, [[Data]], its own properties, [[Instance]], [[Connected]], the queue of pending microtasks (`create`, `destroy` and the microtask `flush`) and the generation of the next instance. An instance (`Inst V`) is abstracted to its generation; its props record (`props`, written by SetInstanceProp, [[ref:sec-setinstanceprop]]); for each declared prop, the value its derived holds (`cache`) and whether a value the derived read changed since it was last evaluated or assigned (`stale`); the values its DOM shows (`shown`); whether the derived of a reflected declared prop changed since the reflect effect last ran (`changed`); and whether a source of the props record that is not a declared prop changed since the DOM last showed it (`restChanged`). `cur` is the value of a declared prop, what a read of its derived returns: the value computed from the props record (the value, or the fallback for undefined, [[ref:sec-propvalue]]) when the derived is stale, the value it holds otherwise.

The operations are those a program performs on an element of the class:

- `setAttribute` and `removeAttribute` call attributeChangedCallback for an observed name ([[ref:sec-host-attribute-changed]]), which stores the converted value in [[Data]] and, with an instance, performs SetInstanceProp (`writeProp`): the props record gets the value; when the value is not SafeEquals to the previous one, the derived of a declared prop of that name becomes stale and the microtask flush is queued unless one is pending ([[ref:batch.microtask]]); otherwise nothing is scheduled.
- `setProp` and `getProp` are HostPropSet and HostPropGet for a name of the definition ([[ref:sec-hostpropset]], [[ref:sec-hostpropget]]), an own property otherwise. Setting a declared prop of an instance assigns its derived through the accessor (`assignProp`, AssignDerived of [[ref:sec-assignderived]]: the derived is evaluated if it is stale, an assignment StrictEquals to its value changes nothing, any other assignment overrides it, [[ref:props.reassign.local]]), with the fallback for undefined ([[ref:ce.compile.accessor-fallback]]), and then performs `flushSync`; setting another prop of the definition performs SetInstanceProp. `readProp` is what a read of a declared prop does besides returning `getProp`: it evaluates the derived, and a value that is not StrictEquals to the one it held is a change.
- `connect` and `disconnect` ([[ref:sec-host-connected]], [[ref:sec-host-disconnected]]).
- `flush` is Flush() for the instance ([[ref:sec-flush]]): the template evaluates the derived of every declared prop, the DOM shows their values and, when `restChanged`, the props record (the effect that shows the other props runs again only when one of their sources changed); the reflect effect (`reflect`) runs again when `changed`, that is when the derived of a reflected declared prop changed since it last ran, at a read, an assignment or this flush ([[ref:sec-createreflecteffect]] step 1). `flushSync` flushes the pending batch, so the queued microtask finds nothing to do and is dropped: a later write queues a new one, after the microtasks queued in between ([[ref:batch.microtask]]).
- `settle` runs the pending microtasks in order.

## Theorems {#sec-annex-d-elements-theorems}

Every theorem is checked by the kernel and listed in `SvelteElements/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. `lake env leanchecker --fresh SvelteElements` replays every declaration of the library and of its imports in the kernel.

### Renderer independence

**Simulation.** For every renderer that satisfies the contract and every program whose calls are valid on the reference store, the renderer runs the program to the end, binds as many variables, and its abstract store corresponds to the reference store variable by variable (`Corr`: the handles of the variables are distinct, the reference store has exactly the variables, and the record of each variable's handle has the same kind and its children and parent are the handles of the corresponding variables):

```lean
theorem exec_corr (R : Renderer V S N) (L : Lawful R) :
    ∀ (p : Prog V) (s : S) (env : List N) (B B' : Store Nat V) (len' : Nat),
      L.inv s → Corr env (L.abs s) B → execRef p B env.length = some (B', len') →
      ∃ s' env', exec R p s env = some (s', env') ∧ L.inv s' ∧ Corr env' (L.abs s') B' ∧
        env'.length = len'
```

Since the reads of a lawful renderer return the variables and values that the reference store returns, the renderer follows the same branch of the program at every read: the implementation makes the same calls, in the same order, whatever the renderer.

**Same tree.** Corresponding stores show the same abstract tree at corresponding nodes (`view_corr`), so:

```lean
theorem renderer_independence {S : Type} (R : Renderer V S N) (L : Lawful R) (p : Prog V) (s : S)
    (hs : L.inv s) (B : Store Nat V) (len : Nat) (h : execRef p Store.empty 0 = some (B, len)) :
    ∃ s' env, exec R p s [] = some (s', env) ∧ L.inv s' ∧ env.length = len ∧
      ∀ j n, env[j]? = some n → ∀ k, (L.abs s').view k n = B.view k j

theorem same_tree_two {S₁ S₂ N₁ N₂ : Type} [DecidableEq N₁] [DecidableEq N₂]
    (R₁ : Renderer V S₁ N₁) (L₁ : Lawful R₁) (R₂ : Renderer V S₂ N₂) (L₂ : Lawful R₂)
    (p : Prog V) (s₁ : S₁) (s₂ : S₂) (hs₁ : L₁.inv s₁) (hs₂ : L₂.inv s₂) (B : Store Nat V) (len : Nat)
    (h : execRef p Store.empty 0 = some (B, len)) :
    ∃ s₁' env₁ s₂' env₂, exec R₁ p s₁ [] = some (s₁', env₁) ∧ exec R₂ p s₂ [] = some (s₂', env₂) ∧
      env₁.length = env₂.length ∧
      ∀ (j : Nat) (n₁ : N₁) (n₂ : N₂), env₁[j]? = some n₁ → env₂[j]? = some n₂ →
        ∀ k, (L₁.abs s₁').view k n₁ = (L₂.abs s₂').view k n₂
```

`same_tree_two` is renderer independence: rendering through any two renderers that satisfy the contract yields, at the node of every variable of the program (every node the program creates: elements, texts, markers, and a mount target when the program creates it), the same abstract tree, attribute values included as the program passed them. A target that exists before the program runs is covered by `exec_corr`, whose `Corr` may relate nodes that exist at the start. `same_tree_as_domRenderer` is the case where one of the two is `domRenderer`; it says nothing about the DOM path of the implementation, which is not a program over `domRenderer` (it stores attribute values as Strings: `[number 5]` in a custom renderer is `"5"` in the DOM, as the tree tests show). The theorems hold for every program, so for whatever sequence of calls the implementation makes through a renderer for mounting, updating, reordering a keyed each block ([[ref:renderer.construct.keyed-each]]), unmounting ([[ref:renderer.mount.unmount]]) and each side of a crossing.

### Crossings

- `place_inPlace_iff`: content is rendered in place exactly when its renderer is the current renderer ([[ref:renderer.cross.when]], [[ref:renderer.construct.components]]).
- `place_embed`, `place_host`: across a crossing, the guest's `embed` is used when it exists, and only otherwise the host's `host` ([[ref:renderer.cross.embed]], [[ref:renderer.cross.host]]).
- `place_cannotCross_iff`: rendering throws `renderer_cannot_cross` exactly when the renderers differ, the guest has no `embed` and the host has no `host` ([[ref:renderer.cross.error]]); `dom_host_needs_embed` is the case of a custom renderer inside the DOM ([[ref:renderer.cross.mount-dom-target]]).
- `teardown_destroy_last`: `destroy` is called at most once, and last, after the guest content and the host node are removed ([[ref:renderer.cross.teardown]]).

These theorems restate the definitions of `place` and `teardown` as the requirements phrase them; they check that the definitions say what the requirements say, and add nothing beyond it.

### Attributes and properties of hosts

- `propName_observed`: when the observed attributes are distinct and configured `attribute` names are lowercase, PropNameForAttribute maps the attribute that `observedAttributes` lists for a prop back to that prop ([[ref:ce.class.observed-attributes]], [[ref:ce.attr.name-default]], [[ref:ce.attr.name-configured]]):

  ```lean
  theorem propName_observed :
      ∀ (defs : List PropDef), (∀ d ∈ defs, ∀ a, d.attr = some a → lower a = a) →
        (observed defs).Nodup → ∀ d ∈ defs, propNameForAttr defs d.observed = d.name
  ```

- `setProp_before`: a prop property set without an instance is stored, coerced to a Boolean for a prop of type `"Boolean"` and unchanged otherwise, and reading the property returns it ([[ref:ce.prop.set-before]], [[ref:ce.prop.set-boolean]], [[ref:ce.prop.set-no-conversion]], [[ref:ce.prop.get]]).
- `setProp_sync`: setting a declared prop of an existing instance updates it and the DOM of the instance synchronously: afterwards the prop reads the coerced value (the fallback for undefined), or a value StrictEquals to it that it held already, the DOM shows the current value of every declared prop, and no microtask flush is pending ([[ref:ce.prop.set-sync]], [[ref:ce.compile.accessor-sync]], [[ref:ce.compile.accessor-fallback]], [[ref:props.reassign.local]]); `cur_assignProp` is the same statement for the assignment alone.
- `setProp_expando`: a name outside the definition becomes an own property and changes neither [[Data]] nor the instance ([[ref:ce.prop.expando]]).
- `attr_change_deferred`: an attribute change leaves the DOM of the instance unchanged until the next flush; an observed attribute stores its converted value in the props record and schedules the flush when that changes the record ([[ref:ce.attr.change]], [[ref:batch.microtask]]); `attr_unobserved`: an unobserved attribute changes neither [[Data]] nor the instance ([[ref:ce.attr.unobserved]]).
- `attr_same_keeps`: an attribute change whose converted value is SafeEquals to the value in the props record schedules nothing, and every declared prop keeps the value its derived holds, in particular a value assigned through the accessor ([[ref:props.reassign.parent-wins]]).

### Reflection

- `reflect_inst`: the reflect effect changes neither the props record of the instance, the values of its props, what its DOM shows, nor the pending microtasks: writing a reflected attribute does not feed back into the prop ([[ref:ce.reflect.no-feedback]]).
- `reflect_sound`: after the reflect effect runs, the attribute of every reflected declared prop is its value converted by ConvertHostValue(d, value, toAttribute), absent when that is null or undefined, under the configured `attribute` or the name, and [[Data]] holds the value of the prop, provided reflected props have distinct names and attribute names ([[ref:ce.reflect.initial]], [[ref:ce.reflect.update]], [[ref:ce.reflect.attribute-name]], [[ref:ce.reflect.remove]], [[ref:ce.reflect.boolean]], [[ref:ce.reflect.json]], [[ref:ce.reflect.plain]], [[ref:ce.reflect.declared-only]]):

  ```lean
  theorem reflect_sound (C : Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
      (hi : h.inst = some i) (hr : reflect C O h = .ok h')
      (hn1 : ((C.defs.filter C.reflects).map PropDef.observed).Nodup)
      (hn2 : ((C.defs.filter C.reflects).map PropDef.name).Nodup) :
      ∀ d ∈ C.defs, C.reflects d = true →
        ∃ a, toAttr O d (cur C O i d.name) = .ok a ∧ getAttr d.observed h'.attrs = a ∧
          getAttr d.name h'.data = some (cur C O i d.name)
  ```

- `flush_reflects`: a flush leaves the props record and the values of the props unchanged, makes the DOM show them, and runs the reflect effect when the derived of a reflected declared prop changed since the effect last ran, so that `reflect_sound` holds after it in that case; otherwise it leaves the attributes and [[Data]] as they are ([[ref:ce.attr.change]], [[ref:ce.reflect.update]], [[ref:sec-createreflecteffect]] step 1). There is no invariant that reflected attributes always show their props: an attribute set to a String whose converted value is SafeEquals to the prop stays as it was set (`"y"` after `"NaN"` for a Number prop, `"007"` after `7`; see [[ref:sec-annex-d-elements-findings]]).
- `boolean_attr_prop`: for a prop of type `"Boolean"`, an attribute gives true when present, whatever its value, and false when absent; true is reflected as the empty String and false removes the attribute ([[ref:ce.attr.type-boolean]], [[ref:ce.reflect.boolean]]).
- `canon_idempotent_boolean`, `canon_string`, `canon_idempotent_number`: writing back an attribute value (converting it to the prop and reflecting it, `canon`) is idempotent: an attribute that reflection wrote is not changed again. For `"String"` and untyped props `canon` is the identity; for `"Number"` it normalizes once (`"007"` becomes `"7"` when the reflect effect runs, [[ref:ce.reflect.update]]; it does not run when the prop does not change, see `flush_reflects`). The String and Number cases assume, as hypotheses on the oracle, the facts of ECMA-262 they use (a String or a Number is not nullish, null is nullish, ToString of a String is that String, ToString after ToNumber is idempotent).

### Lifecycle

- `connect_deferred`: connecting does not create the instance synchronously ([[ref:ce.lifecycle.deferred]]); like the theorems on crossings, it restates the definition.
- `move_keeps`: an element with an instance that is disconnected and connected again before the microtasks run keeps the same instance ([[ref:ce.lifecycle.move]]).
- `disconnect_destroys`: an element that stays disconnected loses its instance when the microtasks run ([[ref:ce.lifecycle.destroy]]).
- `not_connected_no_instance`: an element connected and disconnected before the microtasks run gets no instance ([[ref:ce.lifecycle.not-connected]]).
- `reconnect_creates`: connecting an element without an instance creates, when the microtasks run, an instance of a new generation whose props record holds every stored value and whose DOM shows the value of every declared prop ([[ref:ce.lifecycle.reconnect]], [[ref:ce.attr.change-before]], [[ref:ce.prop.set-before]]).

The other theorems are lemmas: `hd_inj`, `hd_mono`, `hd_lt`, `corr_hd`, `lrel_*`, `orel_*`, `recRel_mono`, `indexIn_hd`, `hasType_*`, `upd_corr`, `detach_corr`, `insert_corr`, `okInsert_corr`, `nextSibling_corr`, `alloc_corr`, `upd_none`, `detach_none`, `insert_none`, `mapM_lrel`, `teardownPre_no_destroy`, `getAttr_*`, `except_bind_ok`, `matches_iff`, `cur_evalProp`, `evalProp_props`, `evalProp_fresh`, `evalAll_spec`, `snapshot_eq`, `snapshot_declared`, `schedule_inst`, `flush_mem_schedule`, `writeProp_spec`, `reflectL_frame_attrs`, `reflectL_frame_data`, `reflectL_spec`, `canon_number`, `initialData_keeps`. The audit also lists `domLawful`, a definition whose fields are proofs (that `domRenderer` satisfies the contract).

### Not proved {#sec-annex-d-elements-not-proved}

- **That the implementation is a program.** That the runtime treats renderer nodes opaquely, so that what it does with a renderer is a `Prog`, is the content of [[ref:renderer.interface.operations]] and is assumed. The renderer independence theorems are about programs; that the program the reference implementation runs for a given template and update is correct (that it builds the tree of the template) is not proved: the generated tests check it.
- **The DOM path of the implementation.** Without a custom renderer, the implementation does not call a renderer: it clones templates, sets some values as properties and stringifies attribute values. That path is not a `Prog` over `domRenderer`, so `same_tree_as_domRenderer` does not relate it to custom renderers; only the generated tree tests compare the two (modulo the String conversion of attribute values).
- **Template semantics.** The library does not connect programs to templates: there is no theorem that the program of a mount shows the denotation of the template. The denotation `denoteL` of the executable is a definition used by the tests, not by the theorems.
- **Crossings end to end.** The connection objects, shared containers ([[ref:sec-syncsharedcontainer]]), context and boundaries across crossings are not modelled; the theorems on crossings concern the choice of the connection and the order of the teardown.
- **Hosts and the reactivity model.** The flush of a host is not derived from the reactivity model of [[ref:sec-annex-d-lean]]: the deriveds of the declared props, the props record, the reflect effect and the template are modelled directly, and that the reflect effect runs again exactly when the derived of a reflected prop changed is the definition of the model.
- **JSON round trip.** Idempotence of writing back is not stated for `"Array"` and `"Object"`; it depends on properties of JSON.parse and JSON.stringify.
- **Termination of `settle`.** `settle` runs at most twice the number of pending microtasks plus two; that this suffices (a creation schedules at most one flush, a flush schedules nothing) is used by the lifecycle theorems for the queues they consider, not proved in general.

## The executable {#sec-annex-d-elements-executable}

`svelte-model elements` ([[ref:sec-annex-d-core-executable]]) reads one object with a field `mode`:

- `host`: `config` (the `props` configuration: `name`, `attribute`, `reflect`, `type`), `declared` (the declared props, with a fallback value code or null), `boolBindings` (names bound to a Boolean literal), `steps` (`setAttr`, `removeAttr`, `setProp`, `connect`, `disconnect`, `move`, `settle`, `flush`) and `observe` (property names). `flush` is `flushSync()`. It writes the props definition, the observed attributes and, after each step, the attributes of the element (sorted), the content of the instance (null without one; its generation, the values its DOM shows for the declared props and for the other props), and the values of the observed properties, read in order, as a test reads them (`readProp`: a read evaluates the derived of a declared prop, which matters for the reflect effect), or `error` for an exception (after which it stops).
- `tree`: `template` (elements with attributes, text runs, `if` blocks on a variable and keyed `each` blocks over a variable, whose items are read as `item`) and `steps` (the scope of each step). It writes, for each step, the serialization of the tree the template shows, without comments, as a custom renderer holds it (non-String attribute values written `[type value]`) and as the DOM holds it (attribute values as Strings).

Value codes are `u`, `n`, `true`, `false`, `NaN`, `i:<integer>`, `s:<string>` and `a:<integers>`. The executable uses a concrete oracle (`Concrete.lean`): integers, NaN, Strings and arrays of integers, ToNumber of decimal integer Strings (anything else is NaN), JSON.parse of literals, integers and Strings without escapes (anything else throws), IsStrictlyEqual as `sameValue` and SafeEquals as `safeEq` (each array is a new object, equal to nothing).

## Generated tests {#sec-annex-d-elements-tests}

`node tools/gen-lean-elements-tests.js` writes two families of tests into `tests/suite/90-formal-elements/` (kind `runtime`, mode `client` only: custom element classes and renderers exist only on the client):

- **`host-NNN`.** A custom element component with a random `props` configuration (names, `attribute`, `reflect`, `type`), random declared props with fallbacks, and a random scenario of 7 to 11 steps: attribute writes and removals (observed names, a configured prop's own name, and `data-x`), property writes (props of the definition and an expando), connections, disconnections, synchronous moves, `settle` (a `setTimeout`, after which every microtask has run) and `flushSync()`. After each step the test compares the attributes of the element, the content of the shadow root (the generation of the instance, through a module counter; its declared props; the other props, through a rest element), and the property values with the model's output. Each test lists the requirements its scenario exercises.
- **`tree-NNN`.** A random template of elements, text runs, `#if` blocks and keyed `#each` blocks with state variables, compiled twice: with `customRenderer="./renderer.js"` and with `customRenderer={null}`. The renderer of the test is the node store of `Store.lean` transcribed to JavaScript (inserting a fragment inserts its children in order), so it satisfies the contract. The test mounts both, applies the same updates to both, and after the mount and each update compares the tree held by the renderer and the DOM with the model's denotation; it also checks that the item elements of kept keys are the same nodes, and that unmounting empties the target. Renderer independence predicts that both trees are the model's.

`--seed` (default 1) and `--count` (default 30 host tests, and two thirds as many tree tests) select the programs; the suite is generated with the defaults (50 tests). The model was also run against the reference implementation (`svelte` 5.59.2) for seeds 2 to 12 with `--count 100` (167 tests each) and seeds 13 to 18 with `--count 200` (334 tests each): 3841 tests, all passing. `--model` is the command that runs the model (default `formal/lean/.lake/build/bin/svelte-model elements`), and `--check` compares a fresh generation with the files in place. The tests run with `node tests/harness/run.js suite/90-formal-elements`.

## Findings {#sec-annex-d-elements-findings}

Running the generated tests against the reference implementation (`svelte` 5.59.2) found five errors of the model, one under-specified clause, and one consequence of a known defect of the reference implementation; a review of the model against the spec found one more inaccurate clause. The tree tests never failed.

**Errors of the model**, each corrected; the spec already required the behaviour the tests showed:

- The reflect effect ran again at every flush after a write to a reflected prop. It runs again only when the derived of a reflected prop changed: a fallback `true` replaced by an explicit `true` does not run it ([[ref:sec-createreflecteffect]] step 1, [[ref:sec-reactivity-equality]]).
- `flushSync` left the queued microtask flush pending, so a write after it did not queue a new one: a flush ran before a destruction queued in between and reflected `NaN` over an attribute the program had just set. The microtask belongs to the batch that `flushSync` flushed ([[ref:batch.microtask]]).
- Setting a declared prop through the accessor wrote the props record. It assigns the derived (a local assignment): an attribute whose value does not change the props record leaves the assigned value in place, so after `el.flag = false`, `el.setAttribute('flag', '')` on a host whose record already holds true keeps `el.flag` false ([[ref:props.reassign.parent-wins]]).
- Reading a property did not evaluate the derived. After `el.removeAttribute('flag')`, a read of `el.flag` (false), then `el.flag = true`, the derived changed twice, so the reflect effect runs and writes the attribute back. Without the read in between, see the defect below.
- Setting a prop of the definition that is not declared to undefined, while the props record has no such property, does not change its source (SafeEquals), so the DOM does not show the new property (a `k in rest` test is not run again).

**Under-specified: the equality of the props record.** The sources of the props record of a class component use SafeEquals ([[ref:sec-safeequals]]; Annex B, [[ref:sec-createclasscomponent]] step 1), but [[ref:sec-host-connected]] (steps 11 and 12) and SetInstanceProp ([[ref:sec-setinstanceprop]]), which writes "as an assignment to a source does", do not connect the host's props record to that. The difference is observable. For a reflected prop `n` of type `"Number"`, `el.setAttribute('n', 'x'); flushSync()` reflects `"NaN"`. Then `el.setAttribute('n', 'y'); flushSync()` leaves `"y"`: NaN is SafeEquals to NaN, so nothing changed and the reflect effect does not run. With StrictEquals it would write `"NaN"` again. The model uses SafeEquals (`Oracle.safeEq`). Resolved: step 1 of SetInstanceProp now writes as an assignment to a source with SafeEquals does, with an absent property compared as undefined, and [[ref:ce.reflect.same-value]] states the NaN case (test `19-custom-elements/reflect-same-value-not-rewritten`).

**Inaccurate: the rewrite of a reflected attribute.** [[ref:ce.reflect.update]] ([[ref:sec-createreflecteffect]]) says that setting the observed attribute of a reflected prop "therefore rewrites the attribute at the next flush": `"false"` becomes the empty String and `"007"` becomes `"7"`. That holds only when the converted value changes the prop. With `props: { flag: { reflect: true, type: "Boolean" }, n: { reflect: true, type: "Number" } }` and `let { flag, n } = $props()`, set the attributes `flag=""` and `n="7"`, connect and settle, then `el.setAttribute('flag', 'false'); el.setAttribute('n', '007')` and settle: the reference implementation leaves `flag="false"` and `n="007"`, because true and 7 are SafeEquals to the values the props already have. The model gives the same (`flush_reflects`). Resolved: the examples of [[ref:ce.reflect.update]] now start from a value that the conversion changes, and [[ref:ce.reflect.same-value]] requires that the attribute is not rewritten when the converted value is SafeEquals to the prop (test `19-custom-elements/reflect-same-value-not-rewritten`).

**Defect of the reference implementation (sveltejs/svelte#19057) on hosts.** Take a component with `let { flag = true } = $props()` and `props: { flag: { reflect: true, type: "Boolean" } }`. With an instance whose attribute `flag` is present, run `el.removeAttribute('flag'); el.flag = true;` with no read in between. The reference implementation then reads `el.flag` as false and leaves the attribute absent: it compares true with the stale value of the derived (true) and discards the assignment. The spec requires `el.flag` to be true synchronously ([[ref:ce.prop.set-sync]], [[ref:derived.override.stale]]) and the reflect effect to write the attribute back. The model follows the spec, and a probe test checked the behaviour of the reference implementation. The generated tests read every observed property after every step, which evaluates the derived, so they do not exercise this case; the conformance test `19-custom-elements/prop-set-after-attribute-removed` does, and is an expected failure of [[ref:sec-annex-f-override-stale]].

## The rest of chapters 19 and 22 {#sec-annex-d-elements-full}

The files under `SvelteElements/Full` extend the model of hosts and renderers to the parts of [[ref:sec-custom-elements]] and [[ref:sec-custom-renderers]] that the sections above leave out. Each file is a small model of one clause, built on `Host.lean` and `Crossing.lean` where they apply, and the theorems state requirements of that clause. Some of them restate their definition (the definition is the requirement written as a function); they are listed as such below.

### Element classes, upgrades and own assignments

`Class.lean` models the shadow root options of [[ref:sec-createcustomelementclass]] (`shadowInit`, `ctorShadowRoot`, `publicShadowRoot`, and the `target` the instance is mounted in), the definition of the element by [[ref:sec-definecomponentelement]] (the registry, the `extend` function called once, the HMR case, no tag), the exports of an instance read through the element, and the **upgrade** of step 9 of [[ref:sec-host-connected]]: `createU` is `create` of `Host.lean` preceded by `adopt`, which, for each prop of the definition without a stored value, takes the value of an own property of that name that is not undefined, stores it and deletes the own property. `upgrade` builds the host of an element that had attributes and own properties before its class was defined (attributeChangedCallback for the observed ones, then connectedCallback). `Own.lean` models the component's own assignment to a declared prop (`selfAssign`: a local assignment of the derived, [[ref:props.reassign.local]], that schedules a flush).

- `createU_eq_create`: for an element without own properties named like a prop, `createU = create`. The upgrade model is a conservative extension, and the theorems of [[ref:sec-annex-d-elements-theorems]] hold for it unchanged.
- `upgrade_own_property` ([[ref:ce.lifecycle.upgrade]]):

```lean
theorem upgrade_own_property (C : Comp V) (O : Oracle V) (h h' : Host V) (d : PropDef)
    (hd : d ∈ C.defs) (hnd : (C.defs.map PropDef.name).Nodup) (v : V)
    (hv : O.isUndefined v = false) (hconn : h.connected = true) (hi : h.inst = none)
    (hdata : getAttr d.name h.data = none) (hown : getAttr d.name h.own = some v)
    (hattrs : ∀ p ∈ h.attrs, propNameForAttr C.defs p.1 ≠ d.name)
    (hc : createU C O h = .ok h') :
    ∃ i, h'.inst = some i ∧ getAttr d.name i.props = some v ∧ getAttr d.name h'.own = none ∧
      (∀ w, setPropU C O h' d.name w = setProp C O h' d.name w) ∧
      getPropU C O h' d.name = getProp C O h' d.name
```

  A property set on the element before the upgrade is the initial value of the prop, and the accessor of the class is used from then on.
- `upgrade_attribute_wins` ([[ref:ce.lifecycle.upgrade]], second sentence): an observed attribute the element had when it was upgraded gives the initial value of its prop, and the own property of that name, if any, stays in place.

```lean
theorem upgrade_attribute_wins (C : Comp V) (O : Oracle V) (attrs : List (String × String))
    (own : List (String × V)) (h h' : Host V) (a s : String) (hmem : (a, s) ∈ attrs)
    (hobs : (observed C.defs).contains a = true) (hu : upgrade C O attrs own true = .ok h)
    (hc : createU C O h = .ok h') :
    ∃ i w, h'.inst = some i ∧ getAttr (propNameForAttr C.defs a) h.data = some w ∧
      getAttr (propNameForAttr C.defs a) i.props = some w ∧
      getAttr (propNameForAttr C.defs a) h'.own = getAttr (propNameForAttr C.defs a) own
```

- `selfAssign_read`, `selfAssign_deferred`, `selfAssign_reflects`, `selfAssign_same` ([[ref:props.reassign.local]], [[ref:ce.reflect.update]]): after the component assigns a declared prop, a read of the property gives the assigned value at once (or a value SameValue to it). The attributes, the stored data and the DOM do not change until the next flush. At that flush a reflected prop writes its attribute and stores the value. An assignment of the value the derived already holds schedules nothing.
- `export_before`, `export_after_create`, `export_after_destroy` ([[ref:ce.class.exports]]): an export read through the element is undefined before the first creation, is the export of the current generation after a creation, and is undefined again after the destruction. `export_before` restates the definition.
- `shadow_default`, `shadow_none`, `shadow_init`, `define_defines`, `define_twice`, `define_hmr`, `define_no_tag` ([[ref:sec-custom-element-class]], [[ref:sec-custom-element-compilation]]) restate their definitions.

### Component events

`Events.lean` models a host with its pending listeners, its component event registrations, its DOM listeners and whether it has an instance, under `add`, `remove`, `create`, and the dispatch of a component event (`dispatchC`) or a DOM event (`dispatchDom`). `removeSpec` is [[ref:sec-host-removeeventlistener]] as written; `removeReq` also removes the listener from the pending listeners.

- `remove_before_creation_spec_called` proves that the algorithm as written violates [[ref:ce.event.remove-before-creation]] (see [[ref:sec-annex-d-elements-full-findings]]):

```lean
theorem remove_before_creation_spec_called (t : String) (l : Nat) :
    dispatchC (runE removeSpec EvHost.new [.add t l, .remove t l, .create]) t = [l] ∧
      active [] [.add t l, .remove t l, .create] = []
```

- `dispatch_req` ([[ref:ce.event.dispatcher]], [[ref:ce.event.dom-listener]], [[ref:ce.event.remove]], [[ref:ce.event.remove-before-creation]]): with `removeReq`, for every sequence of operations without a second add of the same pair, a component event and a DOM event of type `t` call exactly the listeners added for `t` and not removed since, in order:

```lean
theorem dispatch_req (ops : List EvOp) (hn : noDupAdds [] ops) (t : String) :
    ((runE removeReq EvHost.new ops).inst = true →
      dispatchC (runE removeReq EvHost.new ops) t = ((active [] ops).filter (·.1 == t)).map (·.2)) ∧
    dispatchDom (runE removeReq EvHost.new ops) t = ((active [] ops).filter (·.1 == t)).map (·.2)
```

- `removeSpec_eq_removeReq_after`: the two algorithms agree once no listener is pending. `dispatch_no_instance` restates [[ref:ce.event.dispatcher-not-dom]] for a host without an instance. `ref_violates_per_type` shows that a registry keyed by listener alone, as the reference implementation keeps it, loses the registration for type `b` when the listener is removed for type `a` ([[ref:ce.event.registration-per-type]]; [[ref:sec-annex-f-ce-remove]]).

### Slots and custom elements in templates

`Slots.lean` models the `$$slots` record and `children` given to a hosted instance ([[ref:sec-instantiatehostedslot]]), the native `slot` elements created with a shadow root, and the placeholders without one. Its theorems are `slots_object` ([[ref:ce.slot.slots-object]]: a name is in the record exactly when the template has a `slot` of that name and the element has a child for it), `slot_native` ([[ref:ce.slot.native]]), `slot_no_shadow` ([[ref:ce.slot.no-shadow]]), `slot_children` and `slot_children_kept` ([[ref:ce.slot.children]]), and `slot_regular` ([[ref:ce.slot.regular-instance]]: a component rendered as an ordinary component renders its `slot` elements as their passed content or fallback text).

`Data.lean` models SetCustomElementData ([[ref:sec-setcustomelementdata]]) with the JavaScript kind of a value and its String conversion as an oracle (`DOracle`): `data_setter` ([[ref:ce.data.case]]), `data_defined_no_setter` ([[ref:ce.data.defined-no-setter]]), `data_undefined_object` and `data_undefined_primitive` ([[ref:ce.data.undefined-object]], [[ref:ce.data.undefined-primitive]]), `data_seen_sticky` (step 3: once an element with a key was found defined, later calls for that key decide by the setters, as for a defined element), `data_update_rewrites` ([[ref:ce.data.update]]) and `spread_object_attr` ([[ref:ce.data.spread]]). The model reads step 7 as forgetting the String last set when step 6 removes the attribute, which the step does not say (see [[ref:sec-annex-d-elements-full-findings]]): `step7_literal_drops_attr` proves that the literal reading leaves the attribute absent for the values `"x"`, null, `"x"` on an element that is not defined, and `data_set_after_remove` that the model's reading sets it again, as [[ref:ce.data.undefined-primitive]] requires.

### Renderer selection, static semantics and snippets

`Select.lean` models ComponentRendererModule ([[ref:sec-componentrenderermodule]]) for the option values `true`, a String, a function and an invalid value, and the attribute `customRenderer`: `select_true`, `select_string`, `select_function`, `select_attribute` and `select_relative_rejected` ([[ref:renderer.select.true]], [[ref:renderer.select.string]], [[ref:renderer.select.function]], [[ref:renderer.select.attribute]], [[ref:options.compile.custom-renderer-value]]), which restate the clause. For the static semantics ([[ref:sec-custom-renderer-static-semantics]]) it lists the constructs of a component, which of them are restricted, and the HTML rules: `custom_rejected_iff` (a component with a custom renderer is rejected exactly when its `<svelte:options>` has a `css` attribute, whatever its value, or it has a restricted construct), `dom_never_rejected`, `allowed_accepted` ([[ref:renderer.restrict.allowed]]), `custom_no_html_rules` ([[ref:sec-custom-renderer-relaxed-validation]]) and `custom_renderer_not_injected` ([[ref:sec-custom-renderer-css]]).

`Snippets.lean` gives a snippet value the renderer of the component that declared it and places it with `place` of `Crossing.lean`: `snippet_placed` ([[ref:renderer.snippet.owner]], [[ref:renderer.snippet.cross]]: in place exactly when its owner is the current renderer), `mismatch` and `dom_no_check` ([[ref:renderer.snippet.mismatch]]), `raw_in_custom` ([[ref:renderer.snippet.raw]]), `slot_content_crosses` ([[ref:renderer.snippet.slots]]) and `each_render_own_crossing` ([[ref:renderer.snippet.cross]], "each render of the snippet has its own crossing"): rendering a snippet `k` times across renderers with `crossX` of `REvents.lean` (each render with empty content) inserts one node per render into the host tree, that of its own connection or its own marker, registers one teardown per render, and leaves the current renderer as it was.

### Server rendering and module resolution

`Server.lean` server-renders a tree of text, elements and components. `server_renders_nothing` ([[ref:renderer.server.renders-nothing]], [[ref:renderer.server.no-script]]) is proved by induction on the tree:

```lean
theorem server_renders_nothing (ns : List SNode) :
    (ssrList ns).1 = (ssrList (pruneList ns)).1 ∧ (ssrList ns).2 = scriptsList ns
```

The HTML is that of the tree without its custom renderer components, and the instance scripts that run are exactly those of the components that are not custom renderer components and are not inside one. `ce_server_ordinary` and `ce_server_no_css` ([[ref:ce.server.ordinary]], [[ref:ce.server.no-css]]) restate their definitions. `create_renderer_resolution` ([[ref:sec-custom-renderer-module-resolution]], [[ref:renderer.module.create-renderer]]) proves that `createRenderer` returns its argument when the condition `svelte-custom-renderer` or `browser` is set, and throws `custom_renderer_unavailable_on_server` when neither is set.

### Renderer events and exceptions {#sec-annex-d-elements-full-events-exceptions}

`REvents.lean` models the calls an element makes to `addEventListener` and `removeEventListener` of its renderer ([[ref:sec-custom-renderer-events]]). The event type and the capture flag come from the attribute name (`eventOf`).

- `attr_listener_once` ([[ref:renderer.event.listener]], [[ref:renderer.event.handler-update]]): an event attribute adds exactly one listener, whatever the later values of its handler, and that listener calls the last handler. [[ref:renderer.event.no-remove-on-destroy]] is not proved: the model has no destruction step. The generated `revents` tests check it (no call when the component is unmounted).

```lean
theorem attr_listener_once (name t : String) (c : Bool) (he : eventOf name = some (t, c))
    (hd : Option Nat) (hs : List (Option Nat)) :
    (attrRun (attrCreate EvEl.new name hd) name hs).calls = [.add t c 0] ∧
      invoke (attrRun (attrCreate EvEl.new name hd) name hs) name = (hs.getLast?.getD hd)
```

- `spread_balanced` ([[ref:renderer.event.spread]]): for an event property of a spread, the calls alternate add and remove with the same type, options and listener. A listener is attached exactly when the current handler is not nullish.

```lean
theorem spread_balanced (name t : String) (c : Bool) (he : eventOf name = some (t, c))
    (hs : List (Option Nat)) :
    BalFrom t c none (spreadRun EvEl.new name hs).calls
        (SvelteElements.getAttr name (spreadRun EvEl.new name hs).attached) ∧
      (SvelteElements.getAttr name (spreadRun EvEl.new name hs).attached).isSome =
        (hs.getLast?.getD none).isSome
```

- `connection_error`, `cross_restores`, `withRenderer_restores` ([[ref:renderer.cross.connection-error]], [[ref:sec-crossrenderers]], [[ref:sec-custom-renderer-mount]]): an exception of `embed` or `host` propagates (or `renderer_cannot_cross` when no crossing is possible) and leaves the state as it was. A crossing and a mount with a renderer restore the current renderer whether the content renders or throws.

### The executable {#sec-annex-d-elements-full-executable}

`svelte-model elements-full` reads one object with a field `mode`:

- `host`: an upgrade (`pre`: attributes and own properties before the definition), then the steps of `svelte-model elements` plus `selfAssign`. It writes the state after each step, the own properties named like props, and the exports.
- `events`: `add`, `remove`, `create` and `fire` steps. For each `fire` it writes the listeners called, under `removeReq` and under `removeSpec`.
- `slots`: the `slot` elements of a template, the children of the element and the shadow root option. It writes the `$$slots` record, `children` and the rendered slots.
- `data`: a sequence of values for attributes on a defined or undefined element, with or without a spread. It writes, after each update, the attribute and the property of each name.
- `revents`: event attributes, with or without a spread, and a sequence of handler values. It writes the renderer calls and the handler each listener calls.
- `static`: the constructs of a component and its renderer. It writes whether it is rejected and which HTML rules apply.
- `select`: the option and the attribute. It writes the module (null for the DOM) or the compile error.

### Generated tests {#sec-annex-d-elements-full-tests}

`node tools/gen-lean-elements-full-tests.js` writes seven families into `tests/suite/90-formal-elements-full/`: `host-NNN` (an element given attributes and own properties before its class is defined, then a random scenario with own assignments; kind `runtime`, client only; when a prop has both an own property and an observed attribute before the definition, step 9 of [[ref:sec-host-connected]] skips it, and the test never writes or reads that own property afterwards, as the NOTE there asks, and observes the prop only through the instance), `events-NNN` (listeners added and removed before and after the creation, component events dispatched with `createEventDispatcher`, and DOM events; the listeners called are compared in the order they are called), `slots-NNN` (a custom element component with `slot` elements, with and without a shadow root), `data-NNN` (attributes and spreads on defined and undefined custom elements whose setters record their values), `revents-NNN` (a recording renderer, event attributes with and without a spread, handler updates), `static-NNN` (kind `compile` or `compile-error`: restricted and allowed constructs under a custom renderer) and `select-NNN` (the `customRenderer` option as a String, `true`, a function returning a String, null or another value, and the attribute; with the option absent and no attribute, the test is tagged [[ref:renderer.restrict.dom-components]]). The suite is generated with `--seed 1 --count 8` (75 tests) and passes against the reference implementation (`svelte` 5.59.2). Seeds 2 to 7 with `--count 25` (177 tests each) also pass. By default the generator avoids the known defects of the reference implementation: events never remove a listener before the creation or add one listener for two types, spreads use lowercase names, and setters exist only on defined elements. With `--defects` it does not avoid them. The run for seed 11 with `--count 30` failed 6 of 207 tests, each a scenario with a removal before the creation or a listener added for two types ([[ref:sec-annex-f-ce-remove]]). `--check` compares a fresh generation with the files in place (`node tools/check-lean-tests.js --only elements-full`).

### Findings {#sec-annex-d-elements-full-findings}

**Inconsistent: removeEventListener before the creation.** [[ref:sec-host-removeeventlistener]] removes the listener from the DOM and from the registrations of an existing instance. It does not remove it from `[[PendingListeners]]`, so when the instance is created later, step 1 of [[ref:sec-host-addeventlistener]] has left it there and it is registered. `remove_before_creation_spec_called` proves that the algorithm calls the listener, which [[ref:ce.event.remove-before-creation]] forbids. The algorithm now also removes `listener` from `host.[[PendingListeners]][type]` (step 2), as the Svelte 4 fix (sveltejs/svelte#13556) does; `removeReq` is that algorithm, and `dispatch_req` proves that it meets the requirements. `removeSpec` and `remove_before_creation_spec_called` are about the earlier algorithm.

**Inconsistent: spread names on custom elements.** Step 6.i of [[ref:sec-applyspreadattributes]] normalizes the property name of a spread on an HTML element. Custom elements are not excepted, so a camelCase setter is not found and the value becomes an attribute. [[ref:ce.data.spread]] asks for "a setter with that name", and [[ref:ce.data.server-spread-case]] keeps the case. The reference implementation lowercases (`normalize_attribute` in `attributes.js`; open issue sveltejs/svelte#16590). With a defined `x-camel-ef` whose class has `set camelBar(v)`, `<x-camel-ef {...{ camelBar: 'y' }} />` sets the attribute `camelbar="y"` and does not call the setter, while `<x-camel-ef camelBar="z" />` calls it with `"z"`. A probe test against `svelte` 5.59.2 confirmed both. Step 6.i now keeps the case of names on custom elements; the reference implementation's behavior is a defect ([[ref:sec-annex-f-ce-spread-case]], test `19-custom-elements/data-spread-camel-case-setter`). The generated tests use lowercase names only.

**Inaccurate: null in a spread on a custom element without a setter.** For a custom element whose class has no setter of that name, steps 6.k and 6.m of [[ref:sec-applyspreadattributes]] call `setAttribute(name, v)` for every value, so null would be written as `"null"`. [[ref:ce.data.spread]] and the reference implementation remove the attribute instead: with `{...props}` going from `{ foo: 'a' }` to `{ foo: null }`, `foo` is removed. The model follows the requirement, and step 6.k now applies to a custom element without a setter of that name too (test `19-custom-elements/data-spread-null-no-setter`).

**Inconsistent: the String last set after a removal.** Step 7 of [[ref:sec-setcustomelementdata]] skips `setAttribute` when ToString(value) equals "the value this algorithm last set for the attribute", and step 6 removes the attribute for undefined or null without saying that this resets the value last set. Read literally, the values `"x"`, null, `"x"` on an element that is not defined set the attribute, remove it, then leave it absent, which contradicts [[ref:ce.data.undefined-primitive]] and [[ref:ce.data.update]] (`step7_literal_drops_attr`). The reference implementation stores null in its cache of attribute values when it removes the attribute (`set_attribute` in `attributes.js`), so the third value sets it again: a probe with `<zz-undef-probe7 foo={v.foo}>` and the values `"x"`, null, `"x"` against `svelte` 5.59.2 read the attribute as `"x"`, null, `"x"`. The model follows the reference implementation (`setCEData` forgets the value on a removal; `data_set_after_remove`). Step 6 now also forgets the value this algorithm last set for the attribute (test `19-custom-elements/data-set-after-remove`); `step7_literal_drops_attr` is about the earlier text.

**Under-specified: an initial undefined in a spread.** Step 6.c of [[ref:sec-applyspreadattributes]] skips a property whose value is undefined and was undefined before, including the first time, so a setter is not called with undefined at mount. [[ref:ce.data.spread]] did not say so; it now does. The reference implementation agrees with step 6.c, and so does the model.

**Under-specified: event attributes next to a spread.** [[ref:renderer.event.listener]] and [[ref:renderer.event.handler-update]] do not say that on an element with a spread, event attributes are handled as properties of the spread ([[ref:renderer.event.spread]]): the listener is removed when the handler becomes nullish, and none is added for an initial nullish handler. Only step 2 of [[ref:sec-applyspreadattributes]] and [[ref:renderer.attr.spread]] implied it; the three requirements now say it. The first model handled them as event attributes, and the generated tests showed the difference.

### Not proved, and simplifications {#sec-annex-d-elements-full-not-proved}

- **Restating theorems.** These only unfold their definition (`rfl`, or `simp` with the definitions), which transcribes the clause. They record the reading of the clause and check the executable, but do not establish more than it says:
  - classes and exports: `shadow_*`, `define_*`, `export_before`;
  - events and slots: `dispatch_no_instance`, `slot_regular`;
  - custom element data: `data_setter`, `data_defined_no_setter`, `data_undefined_object`, `data_undefined_primitive`, `spread_object_attr`;
  - selection and static semantics: `select_*`, `dom_never_rejected`, `custom_no_html_rules`, `custom_renderer_not_injected`;
  - snippets: `snippet_placed` (its first part), `mismatch`, `dom_no_check`, `raw_in_custom`, `slot_content_crosses`;
  - server and modules: `ce_server_*`, `create_renderer_resolution`;
  - exceptions: `connection_error`, `withRenderer_restores`.
- **Not proved for renderer events.** [[ref:renderer.event.no-remove-on-destroy]]: the model of renderer events has no destruction step, so it is only tested.
- **Not connected to the host model.** Events, slots, custom element data, renderer events and snippets are separate models. They are not composed with `Host` or with renderer programs (`Prog`). Only upgrades and own assignments extend `Host.lean`.
- **Events.** A second add of the same type and listener, and listeners that are not functions, are implementation-defined (Annex E) and not modelled. Events after a re-creation are modelled by `create` only. Capture and the propagation of DOM events are not modelled.
- **Own assignments** of undefined are not modelled ([[ref:props.reassign.fallback]], Annex E).
- **Slots.** Only the first creation is modelled. Changes to the children of the element after the creation, and the case of [[ref:ce.slot.no-shadow]] for a later creation, are not.
- **Not modelled:** the members added by `extend`, the observability of a closed shadow root, the time at which styles are injected, the boundaries that catch renderer errors, the hydration of custom renderers ([[ref:sec-custom-renderer-hydration]]), and the server rendering of markers.
- **SetCustomElementData step 7.** A removal by step 6 forgets the String last set for the attribute, as step 6 now says (see the findings above).
- **Oracles.** The JavaScript kind and String conversion of values (`DOracle`), whether a module specifier is relative, and the names of event attributes are parameters or small concrete functions. No ECMAScript or CSS syntax is axiomatized.

## Simplifications {#sec-annex-d-elements-simplifications}

- **Renderer events, `embed` and `host`.** `addEventListener` and `removeEventListener` are not part of `Renderer`, and `embed` and `host` are modelled only by the choice of `place`. The renderer independence theorems do not cover events. Renderer events and the exceptions of `embed` and `host` are modelled separately in `Full/REvents.lean` ([[ref:sec-annex-d-elements-full]]).
- **Inserting a fragment** is not a valid call of the model (`okInsert`): the contract is not required for it, so the theorems hold for renderers that implement it in any way, and only for programs that do not make it. The implementation does insert fragments; the renderer of the generated tests implements it as [[ref:sec-renderer-objects]] says.
- **An anchor equal to the node.** `insert(parent, node, node)` with node a child of parent is not a valid call of the model either. The table of [[ref:sec-renderer-objects]] allows it (the anchor is "a child of parent") without saying its result; the DOM's `insertBefore` leaves the node in place, the store would move it to the end.
- **Cycles.** A valid `insert` may insert an ancestor of the parent (only the parent itself is excluded), which the store performs and the DOM rejects; programs of the implementation never do it.
- **Renderer exceptions.** In the programs of `Renderer.lean` a renderer's methods cannot throw. The exceptions of `embed` and `host` ([[ref:renderer.cross.connection-error]]) are modelled only in `Full/REvents.lean`, apart from programs.
- **Lowercasing.** In `Host.lean` ([[ref:sec-annex-d-elements-pkg-19-03]] has String.prototype.toLowerCase as an oracle), `lower` is `String.toLower`, which lowercases ASCII letters only, where `observedAttributes` uses String.prototype.toLowerCase; the element's `setAttribute` lowercases ASCII letters, as in an HTML document.
- **Bindable props.** The declared props of `Host.lean` are not bindable: an assignment is a local assignment, and the props record keeps its value ([[ref:ce.prop.record]], [[ref:props.reassign.local]]). A bindable prop, whose assignment writes the props record, is modelled only in [[ref:sec-annex-d-elements-pkg-19-03]]; [[ref:ce.attr.change-same]] is stated for the others.
- **Hosts.** `Host.lean` does not model slots ([[ref:sec-custom-element-slots]]), events ([[ref:sec-custom-element-events]]), exports, the shadow root options, custom elements in templates ([[ref:sec-custom-element-data]]) or server rendering; `Full/` models them separately ([[ref:sec-annex-d-elements-full]]). The upgrade of step 9 of [[ref:sec-host-connected]] and the component's own assignments extend `Host.lean` there. `extend` and styles are not modelled. An exception while an instance is created leaves the host as it was before the creation microtask ([[ref:ce.lifecycle.creation-error]] leaves the values already stored).
- **Microtasks.** The pending microtasks of a host are its own queue; microtasks of other code and the exact number of ticks of `await` are not modelled. The microtask flush is scheduled at most once while one is pending, and `flushSync` drops it.
- **Deriveds of declared props.** A re-evaluation that gives a value StrictEquals to the one the derived held stores the new value (they differ only for `+0` and `-0`, [[ref:reactivity.equality.signed-zero]]; the concrete domain has no `-0`). Likewise, a write to the props record that is SafeEquals to the value there stores the new value in `props`, where the source keeps the old one (they differ for `-0` over `+0`). After a local assignment, the fallback of a simple fallback expression may be replaced by the assigned value (Annex E, [[ref:props.reassign.fallback]]); this is not modelled, and it cannot arise on a host: after the creation, the props record never gets undefined for a declared prop (attribute values convert to null or a value, and a declared prop is set through its accessor).
- **The DOM of the instance.** The template is assumed to read every declared prop and every other prop a host can be given, as the generated components do: the DOM shows the current values of the declared props at each flush, and the other props when one of their sources changed. In the reference implementation a property of the props record that the instance never read has no source yet, so the first write to it is not a change; the model treats it as one.
- **The concrete oracle** has integers only, ToNumber for decimal integer Strings only, and JSON for literals, integers and Strings without escapes; the generator only produces such values. Its values have no identity, so `sameValue` treats every array as a new object, not StrictEquals even to itself; the generator gives hosts no array values.

## Hosts composed with events, slots, data and styles {#sec-annex-d-elements-ext}

The files `SvelteElements/Ext*.lean` connect the separate models of [[ref:sec-annex-d-elements-full]] to the host model of `Host.lean`. They model nothing new of the language; every definition cites the clauses it composes.

| File | Contents |
| --- | --- |
| `SvelteElements/ExtCompose.lean` | `XHost`: a host (`Host`, with upgrades and own assignments) together with its event registrations (`EvHost`), its DOM listeners, its child nodes, the slots record and `children` of its instance, its shadow root and whether its style element is inserted; `xstep` and `xrunT` (connect, disconnect, microtasks, flushSync, attributes, props, own assignments, add and remove of listeners, append and removal of children) |
| `SvelteElements/ExtComposeProofs.lean` | invariants of `xrunT` and the theorems on events, slots, styles and closed roots |
| `SvelteElements/ExtOwn.lean` | own assignments of undefined (`stale_defined`, `own_undefined_*`) |
| `SvelteElements/ExtDom.lean` | DOM dispatch along the path ancestor, host, shadow root, inner node (`dispatchDOM`), with capture and bubbling; `host_called`, `ancestor_called`, `not_composed_stays`; its connection to runs of `xrunT` (`x_dom_host`, `x_dom_same_listeners`, `x_capture_mismatch`) |
| `SvelteElements/ExtExtend.lean` | the class returned by `extend` (`Ext`): member lookup through the prototype chain, construction and statics |
| `SvelteElements/ExtData.lean` | SetCustomElementData on a Svelte custom element composed with HostPropSet (`applyAct`) and with the upgrade (`actElem`, `dataUpgrade`) |
| `SvelteElements/ExtCommand.lean` | the subcommand `elements-ext` |
| `SvelteElements/AxiomsExt.lean` | the axiom audit of the 108 theorems of these files |
| `tools/gen-lean-elements-ext-tests.js`, `tests/suite/90-formal-elements-ext/` | the test generator and its tests |

### Theorems {#sec-annex-d-elements-ext-theorems}

- **Component events and DOM listeners with the host** ([[ref:ce.event.dispatcher]], [[ref:ce.event.registration-per-type]], [[ref:ce.event.remove]], [[ref:ce.event.remove-before-creation]], [[ref:sec-host-addeventlistener]] step 3, [[ref:sec-host-removeeventlistener]] steps 1 and 3). For every run of `xrunT` from a new host without a listener added twice (`xNoDup`) and in which no instance is destroyed, a component event of type `t` calls, in order, the listeners still added for `t`. The DOM listeners of the element are those that DOM keeps for the program with their `capture` flags (`xactiveDom`). When every removal names the `capture` flag of its listener (`xCaptureMatched`), these, without their flags, are the listeners of component events:

  ```lean
  theorem x_dispatch (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
      (s : Bool) (ops : List (XOp V)) (r : XHost V × List EvOp)
      (hr : xrunT C O tpl css (XHost.new cfg s) ops = .ok r) (hnd : ∀ g, XLog.destroyed g ∉ r.1.log)
      (hn : xNoDup [] ops) (t : String) :
      (r.1.h.inst.isSome = true →
        dispatchC r.1.ev t = ((xactive [] ops).filter (·.1 == t)).map (·.2)) ∧
      r.1.dom = xactiveDom [] ops ∧
      (xCaptureMatched [] ops → r.1.dom.map proj = xactive [] ops)
  ```

  Without `xCaptureMatched` the two can differ: after `addEventListener(t, l, { capture: true })` and `removeEventListener(t, l)`, DOM keeps the listener and the component event registration is gone (`remove_capture_mismatch`).
- **Capture and propagation of DOM events** ([[ref:ce.event.dom-listener]], [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)). `dispatchDOM` is the DOM algorithm, an external standard, for the path ancestor, host, shadow root, inner nodes. `host_called`, `ancestor_called` and `not_composed_stays` are facts of that algorithm for any listeners: the listeners of the host are called once each, capture listeners first, for an event dispatched on the host or composed from its shadow tree, whether or not it bubbles; an ancestor's non-capture listeners only when the event bubbles; an event that is not composed reaches neither the host nor its ancestors. The theorems on the composed host take the listeners of the host node from a run of `xrunT`: `x_dom_host` (the host's calls are the capture and then the non-capture listeners of `xactiveDom` for the program), `x_dom_same_listeners` (under `xCaptureMatched`, with an instance and no destruction, they are a permutation of the listeners of a component event of the same type, capture ones first), and `x_capture_mismatch` (after the two operations above, a DOM event still calls `l` on the host and a component event does not).
- **Slots with the host** ([[ref:ce.slot.slots-object]], [[ref:ce.slot.children]], [[ref:ce.slot.native]]). `x_dollar_slots`: at the step that creates an instance, `$$slots` has the key `k` iff the template has a slot named `k` and the host has a child for it then. `x_kids_frame`, `x_kids_run`: `append` and `removeChild` change only the child nodes, not the slots record, `children`, the props part, the registrations or the log (that no other operation changes the child nodes is the simp lemma `xfirst_kids` and the definition of `xmid`). `x_assigned_append`: on a host with a shadow root, each `slot` element of the template renders a native `slot` element, and a child appended at any step, after the creation included, whose slottable name is that native slot's name is assigned to it, while `$$slots` stays as it was. `x_comment_only`: a host whose only child is a comment has `$$slots.default` truthy and shows the fallback of the default slot. `x_default_attr`: a child element with `slot="default"` makes `$$slots.default` truthy but is assigned to no native slot, since the default native slot has no `name` and no template slot is named `default`.
- **Style injection time** ([[ref:ce.compile.css-injected]], [[ref:ce.compile.css-before-effects]], [[ref:css.injected.once]]). In every run of a component with `css: 'injected'`, the style element is inserted at most once per root, before the first effects of the first instance, and never again after a destruction and a re-creation:

  ```lean
  theorem x_style (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (cfg : ShadowCfg) (s0 : Bool)
      (ops : List (XOp V)) (r : XHost V × List EvOp)
      (hr : xrunT C O tpl true (XHost.new cfg s0) ops = .ok r) :
      r.1.log.count .style ≤ 1 ∧ (s0 = true → XLog.style ∉ r.1.log) ∧ styleFirst s0 r.1.log ∧
        r.1.styled = (s0 || r.1.log.contains .style)
  ```

  The order within one step (AppendStyles, then the first effects) and the insertion only when the root does not hold the element are built into `xfirst`, which transcribes [[ref:sec-css-output-injected-client]] step 5 and [[ref:ce.lifecycle.no-flush]]; the effects are a log entry, not runs of the effect machine of `SvelteReactivity`. What the theorem adds is the invariant over runs: the root keeps the element across destructions and re-creations, so later instances never insert it again.
- **Closed shadow roots** ([[ref:ce.class.shadow-init]], [[ref:sec-createcustomelementclass]]). `x_closed`: a run with `{ mode: 'closed' }` is the run with `{ mode: 'open' }` with the mode changed, the rendered slots are the same, and only `element.shadowRoot` differs (null for a closed root). It holds by parametricity: no step of the composed model reads the mode, so the theorem records that the algorithms keep their own reference to the root rather than reading `shadowRoot`, and the observability of a closed root is the DOM's `publicShadowRoot`.
- **Own assignments of undefined** ([[ref:props.reassign.local]], [[ref:ce.reflect.update]], [[ref:ce.lifecycle.reconnect]]). `stale_defined`: in every run of `Host` steps, a prop whose derived is stale has a value in the props record that is not undefined, so the Annex E case of [[ref:props.reassign.fallback]] never arises on a host. `own_undefined_read`: after the component assigns undefined to a declared prop, reading its property gives undefined, not the fallback. `own_undefined_reflect`: for a reflected prop the next flush removes the attribute and stores undefined in [[Data]]. `own_undefined_reconnect`: an instance created with undefined stored in [[Data]] starts with the fallback.
- **Members added by `extend`** ([[ref:ce.class.extend]]). `extend_member`, `extend_prop_get`, `extend_prop_set`, `extend_prop_shadowed`: a member of the extended class shadows the accessor of a prop of the same name, and otherwise the prop accessors of the Svelte class are used; `extend_attach_shadow`, `extend_no_shadow`: the constructor attaches the shadow root through the prototype chain, so an `attachShadow` defined by the extension is called; `extend_static`: static members of the extension are visible on the class. These restate the definitions `lookup` and `construct`, which model the prototype chain as a lookup in three lists; only `extend_prop_get` and `extend_prop_set` connect them to the host model (`getProp`, `setPropU`).
- **Custom element data** ([[ref:ce.data.setter]], [[ref:ce.data.undefined-object]], [[ref:ce.data.undefined-primitive]], [[ref:ce.lifecycle.upgrade]]). The action of SetCustomElementData is performed on the host model: `applyAct` on a defined element, and on an element not defined yet, `actElem` (what the action leaves on the element: an own property for a property assignment, an attribute for `setAttribute`) followed by the upgrade of `Full/Class.lean` (`dataUpgrade`). `data_defined`: on a defined Svelte custom element the value reaches HostPropSet unchanged. `data_object_before_define`: before the definition, an object becomes an own property, which the upgrade adopts unconverted. `data_primitive_before_define`: before the definition, a primitive becomes an attribute, and the prop starts with ConvertHostValue of its String, so a Number given to a prop without a type reaches the component as a String.

### The executable and the tests {#sec-annex-d-elements-ext-tests}

`svelte-model elements-ext` reads an object with `mode`: `compose` (a program of `XOp`, with `fire`, `dom` and `observe` steps; it writes the listeners called and, for `observe`, the instance, `$$slots`, the assigned nodes of each native slot, the number of native slot elements, whether the style element is in the root, the log of style insertions, effects and destructions, and whether `shadowRoot` is public), `own`, `data` and `extend`.

`node tools/gen-lean-elements-ext-tests.js` writes five families into `tests/suite/90-formal-elements-ext/`:

- `compose-NNN` and `recreate-NNN`: a legacy custom element with `createEventDispatcher`, slots and a style sheet; listeners on the host and on an ancestor, capture and non-capture, with DOM events dispatched on the host and inside the shadow root, bubbling or not, composed or not; child elements with and without `slot` attributes (`slot="default"` included), text and comments. Every `compose` program ends with a removal whose `capture` flag differs from the addition's and one whose flag is the same, each followed by a component event and a DOM event of that type (`x_capture_mismatch`, `x_dom_same_listeners`).
- `own-NNN`: a runes custom element that assigns values, undefined included, to a reflected prop with a fallback, across disconnections; attribute changes come right after a local assignment and before the flush, which makes the derived of the prop stale (`stale_defined`).
- `data-NNN`: a template that renders the element before and after its class is defined; the executable runs `dataUpgrade` and `applyAct`.
- `extend-NNN`: the class returned by `extend`; the test takes from the model only the construction events (whether the extension's `attachShadow` is called and whether the fields exist then). The lookups of the model appear only in an assertion message; the test checks the members and prop accessors directly.

The suite is generated with `--seed 1 --count 6` (30 tests) and passes against `svelte` 5.59.2. The generator avoids the defects of [[ref:sec-annex-f-ce-remove]]: it never removes a listener before the creation and never adds one listener for two types, so [[ref:ce.event.registration-per-type]] is proved but not tested. The fallbacks of `own-NNN` are simple literals, so [[ref:props.reassign.fallback]] (non-simple fallbacks) is not tested either. Seeds 2 to 5 with `--count 10` (42 tests each) pass except `recreate-003` of seed 2 and `recreate-008` of seed 4, both the finding below, which the model does not follow yet. It is registered in `tools/check-lean-tests.js` as `elements-ext`.

### Findings {#sec-annex-d-elements-ext-findings}

**Inconsistent: `$$slots.default` after a re-creation.** [[ref:ce.slot.children]] says that the `children` value stored by the first creation is passed to instances created on later connections, even if the host no longer has children. [[ref:ce.slot.slots-object]] says that `$$slots` contains exactly the names for which the host had a child when the instance was created. The reference implementation computes `$$slots` from the props (`sanitize_slots` sets `default` when `props.children` is truthy), so a re-created instance has `$$slots.default` truthy with no default-slot child. A legacy `<svelte:options customElement="x-min-slots" />` component with `<slot />` and an export returning `Object.keys($$slots)`, given a text child, connected, then with the child removed, disconnected and reconnected, returns `['default']` the second time, where [[ref:ce.slot.slots-object]] gives `[]`. The model follows the requirement as it was then. The requirement now also includes `default` when the instance receives a truthy `children` prop, as the reference implementation does (test `19-custom-elements/slot-default-recreated-legacy`). The model (`x_dollar_slots`) has not been changed: it still gives `$$slots` from the children at the creation only, so it differs from the corrected requirement for a re-created instance whose host has lost its default-slot child, which is what `recreate-003` of seed 2 and `recreate-008` of seed 4 show; the committed suite (seed 1) has no such case.

**Model correction: `slot="default"`.** HTML assigns a slottable to the `slot` element whose name equals its own ([DOM find slottables](https://dom.spec.whatwg.org/#find-slottables)). The default native slot of a Svelte custom element has no `name` ([[ref:sec-instantiatehostedslot]] step 2.a), so an element with `slot="default"` is assigned to no native slot, while step 5 of [[ref:sec-host-connected]] counts it for `$$slots.default`. The first version of `htmlSlot` assigned it to the default slot. `htmlSlot` now returns the DOM slottable name and `assigned` compares it with `nativeName`, which is `nameAttr` with the empty String for the default slot (`x_default_attr`). `svelte` 5.59.2 agrees: `assignedNodes()` of the default slot is empty and `$$slots` is `['default']`.

### Not proved, and simplifications {#sec-annex-d-elements-ext-not-proved}

- **One element.** The composed model has one host, one ancestor and the shadow tree of one inner node; `stopPropagation`, `once`, `passive` and listeners that are not functions are not modelled. The executable has no props in `compose` (props are covered by `own` and the existing `elements-full` host mode). The listeners of the ancestor are an input of `x_dom_host`, not a run.
- **DOM.** `dispatchDOM`, and the DOM rules of adding and removing listeners (`addDom`, `xactiveDom`), transcribe the DOM Standard, an external standard; nothing about them is derived. `htmlSlot` is DOM's slottable name.
- **Destruction.** `x_dispatch` assumes no instance was destroyed: listeners across a re-creation are implementation-defined in part (Annex E), and only `create` is modelled for them. `x_dom_same_listeners` also assumes that every removal names the `capture` flag of its listener.
- **Styles.** The effects of an instance are a log entry written by `xfirst`, not runs of the effect machine; the order "style, then effects" within a step is built into `xfirst` (see `x_style`). `styled` is per root; the order of `style` elements of several components in one root and `css: 'external'` are not modelled.
- **Closed roots.** `x_closed` holds by parametricity (no algorithm reads the mode); the restriction of `element.shadowRoot` itself comes from DOM, which is not modelled beyond `publicShadowRoot`.
- **`extend`.** The extension is a list of member names with fields, prototype members and statics, and lookup is a search of three lists; the theorems restate `lookup` and `construct`. JavaScript class semantics (super calls, getters defined on the extension that call the Svelte accessors) is not modelled.
- **Data.** `data_*` cover one prop and its own attribute name; spreads are covered by `Full/Data.lean` only. An own property created by a property assignment on an undefined element is ECMAScript OrdinarySet, transcribed by `actElem`.
- **Slots.** `x_assigned_append` is stated for one step; a template slot with the empty name is not distinguished from the default slot by `nativeName`.
- **Restating theorems.** `xpost_listener`, `extend_member`, `extend_static`, `extend_attach_shadow`, `extend_no_shadow`, `lookup_*`, the simp lemmas `xmid_*`, `xlife_*` and `xfirst_*` unfold their definitions.

## Extension: events, exceptions, fragments and hydration {#sec-annex-d-elements-rext}

Files `RendererExt.lean` (definitions), `RendererExtProofs.lean`, `RendererExtTemplates.lean`, `RendererExtHydrate.lean`, `RendererExtStore.lean`, `RendererExtBoundary.lean` and `AxiomsRendererExt.lean` (every theorem of the six files, with `#guard_msgs`). They remove the simplifications of [[ref:sec-annex-d-elements-simplifications]] about renderer events, exceptions, fragments and an anchor equal to the node, prove renderer independence again for the extended programs, and model hydration, the teardown of a crossing and boundaries as programs of the renderer.

### The extended renderers and programs {#sec-annex-d-elements-rext-programs}

`XRenderer` extends `Renderer` with `addEventListener`, `removeEventListener` ([[ref:sec-custom-renderer-events]]) and `connect` (the `embed` or `host` of a crossing, [[ref:sec-crossrenderers]]). All three may throw. `XLawful` extends the contract `Lawful` with an abstraction `labs` of the registered listeners. Each call must act on `labs` as [[ref:sec-renderer-objects]] says: an addition appends the registration, a removal erases it, and the other operations leave it unchanged. A connection either returns no node and changes nothing, or returns a new node and only allocates it.

`insert` is `Store.insertX`, which follows the table of [[ref:sec-renderer-objects]] for the cases that `okInsert` excluded:

- a fragment inserts its children in order and is left empty;
- an anchor equal to the node leaves the node in place, as `insertBefore` of the DOM does;
- otherwise it is the earlier `insert`.

`okInsertX` and `okConnect` are the validity conditions.

`XProg` adds the listener calls, `connect`, `raise` and `boundary body handler next` to `Prog`. `execX` is total: a call that throws stops the run with `Stop.thrown`, which the nearest `boundary` catches ([[ref:renderer.cross.connection-error]]). What the handler of a boundary does is part of the program; `svBoundary` is the handler of a `svelte:boundary` (below). A call on an unbound variable stops with `Stop.stuck`. Every choice that a renderer makes by itself is recorded in the outcome trace `tr`: whether a call threw and with which exception, and the kind of the node of a connection. `execRefX` runs a program on the reference store (`Store Nat V` with the variables as handles, and the registered listeners) and reads these choices from the trace. `domX` is the DOM as an extended renderer; `domXLawful` shows that it satisfies the contract.

### Theorems {#sec-annex-d-elements-rext-theorems}

- `x_exec_corr` is the simulation, for every lawful renderer, by induction on programs. Boundaries are included. It covers the stop, the trace, the invariant, the correspondence of nodes and the correspondence of listeners.
- `x_renderer_independence`: for every lawful renderer, a program that the reference runs to the end on the renderer's trace stops with the same exception. Every variable shows the abstract tree of the reference, and the registered listeners correspond one to one.
- `x_same_tree_two`: two lawful renderers with the same outcomes stop with the same exception (or both complete), show the same trees and register the same listeners on the nodes of the same variables. That is renderer independence with events, exceptions, boundaries, fragment insertion and an anchor equal to the node.
- `unmount_keeps_listeners` and `mount_unmount_calls` ([[ref:renderer.event.listener]], [[ref:renderer.event.capture]], [[ref:renderer.event.no-remove-on-destroy]]): the model's mount program adds one listener per event attribute, and its destruction program `unmountProg` makes no listener call and, for every lawful renderer, leaves the registered listeners as they were. `unmountProg` has no listener call by definition and is not derived from the compiler, so these theorems show that the requirement is consistent with the contract (`remove_lis`), not that the implementation meets it.
- `boundary_catches_connect`: when `embed` or `host` throws inside a boundary, the handler runs from the state before the call and the outcome is recorded. This restates the definition of `execX`.
- `hydrate_custom_renderer` ([[ref:renderer.server.hydrate]], [[ref:renderer.server.renders-nothing]]), a list model without identities: hydrating the server output of a tree of text, elements, DOM components and custom renderer components claims every server node, creates exactly one crossing per custom renderer component, and gives the client mount (`cliL`) without markers. Its conjuncts about `unmountRoot` hold by the definitions of `hydN` and `unmountRoot`.

### Hydration, teardown and boundaries as programs {#sec-annex-d-elements-rext-store}

`RendererExtStore.lean` and `RendererExtBoundary.lean` derive the placement and the removal of the node of a crossing from the calls of the implementation, on the store, where nodes have identities.

- `crossAt` is steps 3 to 7 of CrossRenderers on the host side: `connect` with the parent of the anchor, then the node of the connection or a new marker ([[ref:renderer.cross.no-node]]) is inserted before the anchor. `crossAll` runs it for each custom renderer component of a root. `walkRemove` removes the nodes from a first node to a last one, reading `getNextSibling` before each `remove`: the unmount of a root ([[ref:renderer.mount.unmount]]) and step 14b of the teardown of a crossing ([[ref:renderer.cross.teardown]]).
- `walk_spec`: when the children of a node are `pre ++ seg ++ e :: post`, the walk from the first node of `seg ++ [e]` removes exactly those nodes and changes no other.
- `insert_cross`: a new node inserted before an anchor in `mid ++ [c]` lands between the markers `o` and `c`.
- `hydrate_cross_unmount` ([[ref:renderer.server.hydrate]], [[ref:renderer.cross.node]]): when the target holds `pre ++ o :: mid ++ c :: post` (the root's markers and the server's nodes) and every anchor is in `mid ++ [c]`, the crossings, with any outcomes of `embed` and `host` that do not throw, and then the unmount of the root leave exactly `pre ++ post`, with every node of a crossing detached. `hydrate_cross_unmount_any` states it for every host renderer that satisfies the contract.
- `anchN_marker`, `anchL_marker` and `hydrate_root_unmount` connect it to the server output of `RendererExtHydrate.lean`: the anchor of each custom renderer component at the top level of the root (also inside DOM child components) is the position of its own closing marker inside the root, so the same conclusion holds for the root of any such template.
- `anchor_before_root_stays`: with the anchor at the opening marker of the root (outside its range, as in the reference bug noted after [[ref:renderer.server.hydrate]]), the same unmount leaves the node of the crossing in the target. The property therefore comes from the anchor, not from the model.
- `teardown_removes_content` ([[ref:renderer.cross.teardown]], [[ref:renderer.server.hydrate]] "MUST remove the content of the crossing"): in the container of the guest, removing start, end and every node between them leaves the other nodes of the container and detaches the content.
- `svBoundary start body failed next` is a `svelte:boundary` with a renderer: when the content throws, every node that the content created (the variables from `start`, among them the node of each crossing) is removed, then `failed` renders with the error. `execRefX_dom` shows that a run never deletes a node. `svBoundary_failed` ([[ref:renderer.construct.boundary]], [[ref:renderer.cross.boundary]]): when the content throws, the boundary runs `failed`, then `next`, from a store in which every node of the content is detached. `svBoundary_removal_any` states the removal for every renderer that satisfies the contract.

### Generated tests {#sec-annex-d-elements-rext-tests}

`tools/gen-lean-ssr-renderer-ext-tests.js --lib elements` writes `tests/suite/90-formal-elements-renderer-ext`. The expected values come from `tools/lean-ssr-renderer-ext-run.lean`.

- `events-NNN`: random custom renderer content with elements, static attributes and event attributes. It is mounted with an `anchor` into a target that has other children, then unmounted. The tests compare the tree after each step with `execX domX` of `mountList` and `unmountProg`. They also check one `addEventListener` per event attribute, no listener call on destruction, and the listeners that stay on the removed elements. A probe of the test renderer shows that svelte 5.59.2 inserts fragments there; it never passed an anchor equal to the node, so that case is not checked against svelte.
- `hydrate-NNN`: random DOM content with DOM child components and custom renderer components, mounted and hydrated. The DOM must be `cliL`. In hydrate mode, every DOM node outside the crossings must be the server's node, by identity ([[ref:api.hydrate.adopt]]), and the harness checks that unmount leaves nothing.

All 16 tests pass against `svelte` 5.59.2 (32 runs), and so do 60 more of seed 5. A root whose only content is a custom renderer component, directly or through DOM child components that have no other content, is left out. That is the reference bug noted after [[ref:renderer.server.hydrate]]; it also occurs when the component is nested in such a DOM child component.

### Not proved, and simplifications {#sec-annex-d-elements-rext-not-proved}

- **Connections.** The node of a connection is assumed new (`connectSome`). What `embed` and `host` do with the other renderer is not modelled: the crossing's container and the content on the other side are `SvelteElements.Full`. Outcomes are compared, not decided: two renderers agree when they throw at the same calls (`htr`).
- **Programs.** `mountList`, `unmountProg`, `crossAll`, `walkRemove` and `svBoundary` are one admissible sequence of calls, which [[ref:sec-renderer-objects]] leaves implementation-defined. They are not derived from the compiler, so a requirement on the calls of the implementation, such as [[ref:renderer.event.no-remove-on-destroy]], is only shown consistent with the contract. Blocks, updates and spreads are not programs of `XProg` (spreads remain in `Full/REvents.lean`).
- **Hydration.** The store model takes the target with the server's nodes as given, and the crossings at the top level of the root only: a crossing inside an element is inserted into that element, which the unmount detaches with it, but this is proved only in the list model. The claim of the server's nodes, mismatches and recovery are in the list model, without identities. The two halves of a crossing are separate theorems: the host side (`hydrate_cross_unmount`) and the guest side (`teardown_removes_content`); no program runs both renderers. The content of a crossing is not hydrated: it is created as by a mount, which [[ref:sec-custom-renderer-hydration]] says.
- **Boundaries.** `svBoundary` removes every node that the content created, not only its top-level nodes, and the pending snippet, `onerror` and reset are not modelled. The guest content of a crossing in a failed boundary is removed only through `teardown_removes_content`.
- **An anchor equal to the node.** [[ref:sec-renderer-objects]] allows it ("a child of parent") without saying its result. The model leaves the node in place, as the DOM's `insertBefore` does.
- **Cycles.** As before, an `insert` of an ancestor of the parent is valid in the model.

## Integration: programs derived from the client model {#sec-annex-d-elements-rint}

`SvelteElements/RendererInt.lean` derives renderer programs from the client model of the compiler (`SvelteRender`), where [[ref:sec-annex-d-elements-rext]] writes the templates by hand. `AxiomsRendererInt.lean` audits its 31 theorems.

- **Mount and destruction.** An instance of the client model, such as one that `SvelteRender.mount` creates, compiles to a template, `tOfInstL` ([[ref:sec-custom-renderer-nodes]]). It holds the instance's elements with their attributes and listeners, its texts, and the content of its blocks. The template is mounted with `mountList` and destroyed by the model's destruction program, which removes the top-level nodes that the mount created (`topsL`). The destruction is not derived from the client model.
- **Attribute updates.** `attrPatch x old new` is the program that updates the attributes of an element: `setAttribute` for each attribute of `new`, then `removeAttribute` for each name of `old` that `new` does not have. Every value is set again, so every changed value is re-applied ([[ref:attr.runtime.update]]); whether an unchanged value is set again is implementation-defined for custom renderers ([[ref:sec-annex-e-custom-renderers-list]]). `old` and `new` are the attributes of an element's instance before `SvelteRender.update` and those that the update computes (`attrsOf`). The values are the Strings of the client model (`EData.attrs`).

### Theorems {#sec-annex-d-elements-rint-theorems}

- `listenerCalls_mountList`: the listener calls of a mount program are those of the event attributes of its elements, all additions, followed by those of the continuation ([[ref:renderer.event.listener]]).
- `compiled_mount_destroy`: for any instance of the client model, mounting the derived program and then running the model's destruction program makes one `addEventListener` call per listener of the instance and no `removeEventListener` call. The second part holds by construction of the destruction program, which only removes nodes; it shows [[ref:renderer.event.no-remove-on-destroy]] consistent with the model, not that the implementation's calls satisfy it.
- `compiled_destroy_keeps_listeners`: `unmount_keeps_listeners` of [[ref:sec-annex-d-elements-rext]] for the top-level nodes of the derived template: for every renderer that satisfies the contract, the destruction, when it succeeds on the reference store, makes no listener call and leaves the registered listeners as they were.
- `attrsOf_nodup`: an invariant of the client model: the attributes that `attrsOf` computes have distinct names ([[ref:sec-applyattribute]]).
- `uNode_element`, `uNode_dynamic_same`: `SvelteRender.update` keeps a regular element, and a `svelte:element` whose tag is unchanged ([[ref:svelte-element.tag-same]]), with the state that `attrsOf` computes in the new scope.
- `attrPatch_update`, `attrPatch_update_dyn`: when the store node of such an element shows the attributes of its instance before the update, the program `attrPatch` from those attributes to the ones after the update leaves it showing exactly the attributes that `SvelteRender.update` computes ([[ref:attr.runtime.update]], [[ref:renderer.attr.nullish]], [[ref:attr.runtime.nullish-removed]]). `attrPatch_ref` is the same for any two lists whose new names are distinct, and `attrPatch_calls` says that the program makes no listener call.

### Not proved, and simplifications {#sec-annex-d-elements-rint-not-proved}

- **Derived programs.** Mount programs are derived from instances of the client model; the destruction program is the model's, and the destruction of block content during an update (a branch switch, a removed each item) is not a program. Hydration and boundary programs are still the hand-written ones of [[ref:sec-annex-d-elements-rext-store]]. The tree that the derived mount builds on the store is not compared with `SvelteRender.render`; only its listener calls are proved, and that the store shows an instance's attributes before an update is a hypothesis of `attrPatch_update`.
- **Values.** The client model keeps attribute values as Strings (`EData.attrs`), so the derived programs pass Strings. This agrees with [[ref:renderer.attr.value-as-is]] only when the value is a String: for a `data-` or `aria-` attribute with another value, the client model passes its String where a custom renderer receives the value itself. Spread attributes ([[ref:sec-applyspreadattributes]]) are not part of the core language; `svelte:element` uses the per-name rules of an element with a spread.
- **Updates.** Updates of blocks and texts are not programs of `XProg`.
- **Not done:** connections whose node is not new, both sides of a crossing in one program, and blocks as `XProg` programs. The generated tests of this area are those of [[ref:sec-annex-d-ssr-int-tests]]; no test is generated from `RendererInt.lean`, because the calls it proves are those of [[ref:sec-annex-d-elements-rext-tests]].

## Several hosts, re-creations and nested shadow trees {#sec-annex-d-elements-ce-int}

The files `SvelteElements/CEInt*.lean` take the composed host of [[ref:sec-annex-d-elements-ext]] (`XHost`, `xstep`, `xrunT`) over whole programs: re-creations of the instance of one host, documents with several hosts of several classes, dispatch through nested shadow trees with stop flags, and `extend` and closed shadow roots over programs. Every definition cites the clauses it transcribes or composes.

| File | Contents |
| --- | --- |
| `SvelteElements/CEIntHost.lean` | `xcre` (a run of `xrunT` that keeps the entry `children` of [[Data]] and records the child nodes, the `children` attribute and `$$slots` at each creation) and `xtrace` (a run that records the additions and removals of listeners, the creations with the registrations passed to them, and the destructions); `pendOf`, the registrations that steps 16 and 17 of [[ref:sec-host-connected]], step 1 of [[ref:sec-host-addeventlistener]] and step 2 of [[ref:sec-host-removeeventlistener]] keep for the next creation |
| `SvelteElements/CEIntDoc.lean` | `Doc`: hosts of several classes (`Cls`: a component and whether it has a style sheet) in one document, each in a container (the document or the shadow root of another host) and rendering into its own shadow root or into the root of its container, and `dstep` (connection and disconnection cascade over the shadow-including subtree), `drun`; the style elements of every root (`styleSeq`) and the first effects of every class in it (`effSeq`) |
| `SvelteElements/CEIntDispatch.lean` | DOM dispatch with `stopPropagation` and `stopImmediatePropagation` (`dispatchS`) along a path of nodes, and `nestPath`, the path of an event dispatched inside nested shadow trees, with the listeners of each host taken from a run of `drun` |
| `SvelteElements/CEIntExtend.lean` | programs of property reads, writes and host operations on the class returned by `extend` (`erun`, with every write, `.setProp` included, through OrdinarySet over the lookup of the extension), and what code outside a closed shadow root sees (`outsideView`) |
| `SvelteElements/CEIntCommand.lean` | the subcommand `elements-ce-int` |
| `SvelteElements/AxiomsCEInt.lean` | the axiom audit of every theorem of these files |
| `tools/gen-lean-elements-ce-int-tests.js`, `tests/suite/90-formal-elements-ce-int/` | the test generator and its tests |

### Theorems {#sec-annex-d-elements-ce-int-theorems}

- **`$$slots` across re-creations** ([[ref:ce.slot.slots-object]], [[ref:ce.slot.children]], [[ref:ce.lifecycle.unknown-attributes]], [[ref:ce.lifecycle.reconnect]], [[ref:legacy.slots-object]]). `xcre` keeps the entry `children` of [[Data]] (`dataChildren`: step 7.a of [[ref:sec-host-connected]] stores the slot snippet when the default slot has content and the entry is missing or falsy, then step 8 stores the value of an attribute whose prop name is `children`, unconverted, when there is still no entry) and records, at each creation, the child nodes, that attribute (`ca`) and `$$slots`. For every program from a new element, with child node changes, attribute writes (`children` included), connections, disconnections, microtasks and flushes, at every creation, `$$slots` has the key `k` iff the template has a slot `k` and the host has a child for it then, or `k` is `default` and either an earlier creation saw content for the default slot (`KDef`), or the first `children` attribute that a creation found, this one or an earlier one, is a non-empty String:

  ```lean
  theorem x_slots_recreate (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
      (_hc : ∀ d ∈ C.defs, d.name ≠ "children")
      (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V))
      (r : XHost V × Option ChildrenVal × List CObs)
      (hr : xcre C O tpl css (XHost.new cfg s) none [] ops = .ok r)
      (pre : List CObs) (e : CObs) (suf : List CObs) (he : r.2.2 = pre ++ e :: suf) (k : String) :
      k ∈ e.slots ↔
        (k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ e.kids, c.slotName = k) ∨
        (k = "default" ∧ (KDef tpl pre ∨ ∃ s, firstCA (pre ++ [e]) = some s ∧ s ≠ ""))
  ```

  The audit's counterexample to the previous statement (a template with `<slot>` and `<slot name="a">`, no child, `setAttribute('children', 'x')` before the connection) gives `["default"]` in the model and in `svelte` 5.59.2.

- **Listeners across re-creations** ([[ref:sec-host-connected]] steps 16 and 17, [[ref:sec-host-addeventlistener]], [[ref:sec-host-removeeventlistener]]). `x_regs_recreate`: the registrations passed to each creation are `pendOf` of the trace before it (the additions and removals made since the previous creation, which resets the list). `x_listener_lost`: a listener that was not added again between two creations is not registered on the second instance:

  ```lean
  theorem x_listener_lost (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
      (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V)) (r : XHost V × List TEv)
      (hr : xtrace C O tpl css (XHost.new cfg s) [] ops = .ok r)
      (a mid : List TEv) (R1 R2 : List (String × Nat)) (suf : List TEv)
      (he : r.2 = a ++ .cre R1 :: mid ++ .cre R2 :: suf) (p : String × Nat)
      (hp : TEv.add p ∉ mid) : p ∉ R2
  ```

- **Style elements of several hosts, nested** ([[ref:ce.compile.css-injected]], [[ref:css.injected.once]], [[ref:ce.compile.css-before-effects]], [[ref:ce.lifecycle.deferred]], [[ref:ce.lifecycle.target]]). `Doc.new hs` places every host in a container (`Root`: the document, or the shadow root of another host), so a host with `shadow: "none"` inside the shadow root of another host renders into that shadow root, and AppendStyles puts its style element there. Inserting or removing a host runs connectedCallback or disconnectedCallback for it and for the connected hosts of its shadow-including subtree, as DOM does (`dstep`). For every program over such a document, in every root, the style elements are inserted in the order in which the classes with a style sheet first ran their effects in that root (`doc_style_order`), each class at most once per root, and a root holds the style element of a class iff that class has run its first effects there (`doc_style_once`):

  ```lean
  theorem doc_style_order (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
      (ops : List (Nat × XOp V)) (d : Doc V) (h : drun cls (Doc.new hs) ops = .ok d) (r : Root) :
      styleSeq (sig (Doc.new hs : Doc V)) r d.log =
        effSeq (fun k => (cls k).css) (sig (Doc.new hs : Doc V)) r d.log
  ```

  `doc_style_before`: every first run of effects of an instance of a class with a style sheet comes after a style element of that class in the root of the instance, whichever host added it and at whichever earlier step:

  ```lean
  theorem doc_style_before (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
      (ops : List (Nat × XOp V)) (d : Doc V) (h : drun cls (Doc.new hs) ops = .ok d)
      (pre : List (Nat × XLog)) (i g : Nat) (suf : List (Nat × XLog))
      (he : d.log = pre ++ (i, .effects g) :: suf) (r : Root) (k : Nat)
      (hσ : sig (Doc.new hs : Doc V) i = some (r, k)) (hc : (cls k).css = true) :
      k ∈ styleSeq (sig (Doc.new hs : Doc V)) r pre
  ```

- **Nested hosts and stop flags** ([[ref:ce.event.dom-listener]], [[ref:ce.class.shadow-init]], [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)). `dispatchS_prefix`: the calls with stop flags are a prefix of the calls without them. `dispatchS_imm`: after a listener that calls `stopImmediatePropagation()` nothing is called. `dispatchS_stop`: after a listener that calls `stopPropagation()` only listeners of the same node are called. `dispatchS_none_eq`: without stops, `dispatchS` is `dispatchDOM` of [[ref:sec-annex-d-elements-ext]]. `nested_host_called`: a composed event dispatched in the innermost of nested shadow trees calls on every host, when no listener stops it, its capture listeners and then its other listeners. `nested_not_composed`: an event that is not composed reaches no host. `dstep_dom` and `doc_dom_host` connect the two models: the hosts of the path `nestPath` are hosts `e 1, e 2, …` of a document of `drun` (with the containment that `_hnest` states), and the listeners that the dispatch calls on each are those that DOM keeps for the operations of the program on that element, whatever the operations on the others and whatever the connection cascades.
- **`extend` over programs** ([[ref:ce.class.extend]]). A write, `.set` or the host operation `.setProp`, follows OrdinarySet over the lookup of the extended class (`setE`): an own property of the element, a field of D, an accessor of D (whose setter is user code, `acc i = true`) or a data member of D (shadowed by a new own property), and otherwise the property write of the host machine. `extend_conservative`: a program whose reads and writes name only names that D does not define has the same run, step by step, with and without the extension. `extend_member_reach`: an accessor member of D is what the lookup finds in every state that a program reaches. `extend_override`: when D defines `name` as an accessor (and not as a field) and the element has no own property `name`, dropping every write of `name` from any program does not change the final host:

  ```lean
  theorem extend_override (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
      (acc : Nat → Bool) (name : String) (i : Nat) (hp : D.proto.lookup name = some i)
      (ha : acc i = true) (hfd : D.fields.lookup name = none) :
      ∀ (ops : List (EOp V)) (h : Host V), NoOwn name h →
        finalOf (erun C O exports html D acc h ops) =
          finalOf (erun C O exports html D acc h (dropSets name ops))
  ```

  The proof uses `hstep_ownSub` and `setStep_noOwn` (no host operation and no write of another name creates an own property `name`) instead of assuming it.
- **Closed shadow roots** ([[ref:ce.class.shadow-init]]). `closed_unobservable`: for every program, the run with `{ mode: 'closed' }` shows nothing of the shadow tree to code outside it (`outsideView` is empty), and the run with `{ mode: 'open' }` renders the same slots and child nodes and shows the slot elements and inner nodes.

### The executable and the tests {#sec-annex-d-elements-ce-int-tests}

`svelte-model elements-ce-int` reads an object with `mode`: `doc` (hosts of two or three classes, each in the document or, with `"in": j`, in the shadow root of host `j`, connected and disconnected in any order, with microtasks and `flushSync`; it writes the style elements of the head and of each shadow root, in order), `recreate` (`$$slots` of every instance of a legacy custom element whose child nodes and `children` attribute change between creations) and `nested` (the listeners called by a DOM event dispatched inside two or three nested shadow trees, with stop flags). In `doc` the order of microtasks across hosts (a global FIFO queue) is executable only; the theorems are about the order of the log, whatever the scheduling.

`node tools/gen-lean-elements-ce-int-tests.js` writes `doc-NNN`, `recreate-NNN` and `nested-NNN` into `tests/suite/90-formal-elements-ce-int/` (seed 1, count 6: 18 tests, client only). The order of the style elements of the head is observed through the cascade: for each pair of classes a probe element whose color the later style element decides. Odd-numbered `doc` tests connect the last class before the first, so the head order is not ascending (`[2,0]` or `[1,0]`); even-numbered ones put a `shadow: "none"` host inside the shadow root of another host and connect the outer host last, so its connection cascades to the inner one and the inner style element goes to the outer shadow root. The style elements of each shadow root are compared in order by the color of their rules. `recreate` tests set and remove the `children` attribute between creations. All 18 pass against `svelte` 5.59.2, and so do seeds 2 to 5 with `--count 15` (180 tests). It is registered in `tools/check-lean-tests.js` as `elements-ce-int`. Which listeners a re-created instance has is implementation-defined (Annex E), so `x_regs_recreate` and `x_listener_lost` are not tested.

### Findings {#sec-annex-d-elements-ce-int-findings}

**Inconsistent, now resolved: listeners of a re-created instance.** [[ref:ce.event.dispatcher]] requires a component event to call every listener added with `addEventListener`, "whether the listener was added before or after the instance was created". Steps 16 and 17 of [[ref:sec-host-connected]] and the steps of [[ref:sec-host-event-listeners]] instead determine the registrations of an instance created on a later connection, and by them a listener added before the first creation and not added again is not registered on the second instance (`x_listener_lost`): the algorithm violates [[ref:ce.event.dispatcher]]. Annex E ([[ref:sec-annex-e-custom-elements-list]]) makes these registrations implementation-defined, which hides the contradiction but does not resolve it. The reference implementation (`svelte` 5.59.2), with a custom element `pr-ev` whose export `fire()` dispatches a component event `x`: add `pre` before connecting; after the creation add `mid` and `rem` and remove `rem`; then disconnect, wait, reconnect, wait, twice. The listeners called by `fire()` are `pre`, then `pre,mid`, after the first re-creation `mid,rem`, after the second re-creation none, while `dispatchEvent(new CustomEvent('x'))` still calls `pre,mid`. That `rem` is called after its removal is the known defect [[ref:sec-annex-f-ce-remove]] (`removeEventListener` does not remove the listener from `$$l`, the list passed to the next creation; sveltejs/svelte#13556 fixed a related case on the Svelte 4 branch only). That `pre` is lost after the first re-creation and every listener after the second (because `$$l` is emptied after each creation) also violates [[ref:ce.event.dispatcher]]; whether it is a defect of the reference implementation is debatable while the Annex E entry stands. Of the two ways out (the algorithm keeps every listener that was added and not removed across creations, which would make the reference implementation defective after a re-creation; or [[ref:ce.event.dispatcher]] is limited), this document took the second: for an instance created on a later connection, which of the listeners added before its creation are called is implementation-defined, as the Annex E entry says, and only the listeners added after its creation must be called. `x_listener_lost` states what the algorithm of [[ref:sec-host-connected]] gives, one of the allowed behaviors.

**Agreement: style elements of several classes.** With two classes A and B with `shadow: "none"`, connecting B first puts B's style element before A's in the head, as `doc_style_order` gives. A `shadow: "none"` host inside the shadow root of another host puts its style element in that shadow root, also when it is connected by the cascade of the outer host's connection. All generated `doc` tests pass.

**Agreement: `children` attribute and `$$slots`.** An attribute `children` on a host whose component declares no `children` prop is stored by step 8 of [[ref:sec-host-connected]] ([[ref:ce.lifecycle.unknown-attributes]]) and makes `$$slots.default` true when it is a non-empty String, at that creation and every later one; the reference implementation agrees (`recreate` tests).

### Not proved, and simplifications {#sec-annex-d-elements-ce-int-not-proved}

- **Effects.** The first effects of an instance are a log entry of `xfirst`, not runs of the effect machine of `SvelteReactivity`; effects connected to that machine are not done. Within one step, the style element before the first effects (`xpost`) is the transcription of AppendStyles before the flush ([[ref:ce.compile.css-before-effects]]), not derived; `doc_style_before` is about the order across steps and hosts.
- **Scheduling.** The theorems hold for every order of operations in the program; the order in which microtasks of several hosts run is fixed only in the executable (a global FIFO queue). The connection cascade runs the callbacks of the subtree in the index order of the hosts, which is tree order for the generated documents.
- **Nesting.** `Doc.new` takes the container of each host as given and does not check that the containment is acyclic; the generated documents nest at depth one, with at most one host per container. In `doc_dom_host` the containment hypothesis `_hnest` is not used by the proof: the listeners of a host do not depend on where it is.
- **DOM.** `dispatchS` and `xactiveDom` transcribe the DOM Standard, an external standard; `dispatchS_*` and `nested_*` are facts of that transcription. `nestPath` builds the path of nested shadow trees with one inner node per level; slot assignment of the nested hosts and `relatedTarget` are not modelled.
- **`children`.** `x_slots_recreate` assumes that the component declares no prop named `children` (`_hc`); with such a prop, PropNameForAttribute and the prop conversion change what step 8 stores.
- **`extend`.** The extension is still a lookup in three lists (`Ext` of [[ref:sec-annex-d-elements-ext]]); whether a prototype member is an accessor, and that its setter does not write the props of the host, are the parameter `acc`, not code.
- **Closed roots.** `closed_unobservable` combines the parametricity of `x_closed` with `outsideView`, which transcribes DOM's `publicShadowRoot` and the composed tree; it says nothing new about the algorithms of Svelte.
- **Listeners.** The trace of listeners records additions and removals by `(type, id)`; `capture` flags and `once` are not distinguished there.

## Listeners added with `once` {#sec-annex-d-elements-r19}

`SvelteElements/R19Once.lean` runs the composed host of [[ref:sec-annex-d-elements-ext]] (`xstep`) together with the DOM listeners that were added with `once`, and adds two operations: a DOM event of a type that reaches the element, and a component event dispatched by the instance (`dispatchC`). A listener added with `once` is removed by DOM when a dispatch invokes it ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5), which does not call the element's `removeEventListener`. The listeners of the element that a DOM event calls (`domCalls`) are not a new transcription: `domFire_path` and `domFire_nested` prove that they are the calls on the element of `dispatchDOM` ([[ref:sec-annex-d-elements-ext]]) and of `dispatchS` ([[ref:sec-annex-d-elements-ce-int]]) for every event path that reaches it. `SvelteElements/R19Command.lean` is the subcommand `elements-r19`, and `SvelteElements/AxiomsR19.lean` has a `#guard_msgs` for each of the 39 theorems, all with the standard axioms only.

### Theorems {#sec-annex-d-elements-r19-theorems}

- **The DOM dispatch is the existing one** ([[ref:ce.event.dom-listener]], [[ref:sec-host-addeventlistener]] step 3). `domFire_path`: for every event path of `ExtDom.lean` that reaches the element (dispatched on it, or inside its shadow tree and composed, with any ancestors, bubbling or not) and any listeners of the other nodes, the listeners that a DOM event step calls are `callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed))`, so the order (capturing listeners first, then the others, each in the order of addition) comes from `host_called`. `domFire_nested`: the same for the host `j` of a chain of nested shadow trees with `dispatchS`, without stopping listeners.
- **One DOM call for a listener added with `once`** ([[ref:ce.event.dom-listener]], DOM inner invoke step 2.5). `once_sub_dom`: in every reachable state the listeners recorded with `once` are DOM listeners of the element. `once_dom_once`: for every program from a new element of the shape `pre`, `addEventListener(t, l, { capture: c, once: true })`, `mid`, a DOM event of `t`, `mid2`, a DOM event of `t`, `suf`, where `pre`, `mid` and `mid2` never add `l` for `t` and `mid` neither removes it nor dispatches a DOM event of `t`, the first DOM event calls `l` and the second does not. `mid` and `mid2` may contain any other operation, including disconnections, the destruction of the instance and re-creations:

  ```lean
  theorem once_dom_once (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
      (st : Bool) (pre mid mid2 suf : List (OOp V)) (t : String) (l : Nat) (c : Bool)
      (r : OHost V × List (List Nat))
      (h : orun C O tpl css (OHost.new cfg st)
        (pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: suf) = .ok r)
      (hpre : ∀ o ∈ pre, ∀ c', addsE (t, l, c') o = false)
      (hmid : ∀ o ∈ mid, (∀ c', addsE (t, l, c') o = false ∧ removesE (t, l, c') o = false) ∧
        ∀ t', o = .domFire t' → t' ≠ t)
      (hmid2 : ∀ o ∈ mid2, ∀ c', addsE (t, l, c') o = false) :
      ∃ r1 r2, r.2[pre.length + 1 + mid.length]? = some r1 ∧ l ∈ r1 ∧
        r.2[pre.length + 1 + mid.length + 1 + mid2.length]? = some r2 ∧ l ∉ r2
  ```

- **Component events are those of the existing machine** ([[ref:ce.event.dispatcher]], [[ref:legacy.dispatcher.dispatch]], [[ref:sec-host-addeventlistener]] steps 1 and 2, [[ref:sec-host-removeeventlistener]] steps 2 and 3, [[ref:sec-host-connected]] steps 16 and 17). `nd_xstep`: every part of the composed host but its DOM listeners evolves independently of them. `comp_fire`: for every program from a new element, a component event dispatched after a prefix `pre` calls `dispatchC` of the run of `xrunT` on `pre` without `once` and without events (`xops pre`), whatever connections, disconnections and re-creations `pre` contains; when that run leaves an instance, destroys none and never adds a listener for a type it is already added for, these are, by `x_dispatch`, the listeners added for the type and not removed for it since, in the order they were added:

  ```lean
  theorem comp_fire (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
      (st : Bool) (pre suf : List (OOp V)) (t : String) (r : OHost V × List (List Nat))
      (h : orun C O tpl css (OHost.new cfg st) (pre ++ .compFire t :: suf) = .ok r) :
      ∃ xr, xrunT C O tpl css (XHost.new cfg st) (xops pre) = .ok xr ∧
        r.2[pre.length]? = some (dispatchC xr.1.ev t) ∧
        (xr.1.h.inst.isSome = true → (∀ g, XLog.destroyed g ∉ xr.1.log) → xNoDup [] (xops pre) →
          r.2[pre.length]? = some (((xactive [] (xops pre)).filter (·.1 == t)).map (·.2)))
  ```

  `once_comp_called`: a listener added with `once` and not removed with `removeEventListener` afterwards is called by a later component event of its type (under the same conditions), whatever DOM events lie between. `once_dom_comp` puts the two together for one program: the first DOM event of `t` after the addition calls `l`, the second does not, and a component event of `t` after both calls `l`. `comp_same`: every part of the host other than its DOM listeners (`nd`) and the results of every component event are those of the same program in which no listener has `once` and no DOM event is dispatched.

### The executable and the tests {#sec-annex-d-elements-r19-tests}

`svelte-model elements-r19` runs `orun` on an element of a class without props. `node tools/gen-lean-elements-r19-tests.js` writes `once-NNN` into `tests/suite/90-formal-elements-r19/` (seed 1, 10 tests, client only): a legacy custom element whose export `fire(t)` dispatches a component event ([[ref:ce.class.exports]], [[ref:sec-createeventdispatcher]]); listeners added with and without `capture` and `once`, before and after the connection, removals with the same or the other `capture` flag after the instance exists, DOM events dispatched on the element with `dispatchEvent` or composed from a node of its shadow tree (bubbling or not, `domFire_path`), component events with `fire`, and in some programs a disconnection, the destruction of the instance and a re-creation. Every program adds a listener with `once` right after the first creation and then dispatches a DOM event and a component event of its type. Each dispatch is compared with the model, calls and order. The programs avoid what Annex E leaves implementation-defined (a listener added again while it is added for the type; after a re-creation, a component event of a type with listeners added before that creation, [[ref:ce.event.dispatcher]]) and the known defects of [[ref:sec-annex-f-ce-remove]] (a removal of a listener added since the last creation when another creation follows; one listener for two types). All 10 pass against `svelte` 5.59.2, and so do seeds 2 to 5 with `--count 15` (60 tests, 31 of them with a re-creation, 52 with composed events from the shadow tree). It is registered in `tools/check-lean-tests.js` as `elements-r19`.

### Not proved, and simplifications {#sec-annex-d-elements-r19-not-proved}

- `once` is modelled for the listeners of the element only. On a path through nested shadow trees the element's own calls are those of `dispatchS` (`domFire_nested`), but the `once` listeners of the other nodes of the path are not modelled. Listeners that stop the event (`stopPropagation`, `stopImmediatePropagation`), and listeners that add or remove listeners while they run, are not modelled for `once`: every listener of the element for the type is invoked. `passive` and `signal` are not modelled.
- With a destruction before the component event, `comp_fire` gives the listeners as `dispatchC` of the run of `xrunT`; the explicit list of `x_dispatch` needs a run without destruction. Which listeners a re-created instance has is `x_regs_recreate` of [[ref:sec-annex-d-elements-ce-int]], on the trace `xtrace`, which is not linked to `orun` here.
- The trace `xtrace` of [[ref:sec-annex-d-elements-ce-int]] still records listeners by `(type, id)`, without `capture` and `once`.
- The field `ev.dom` of the composed host (the list of DOM listeners of `Full/Events.lean`, without `capture`) is not maintained by DOM events with `once`; the DOM listeners of the composed host are its field `dom`, and no theorem reads `ev.dom`.
- **Still not modelled** in chapter 19: the observability of a closed shadow root beyond parametricity, AppendStyles and the first effects as runs of the effect machine, cascades in other than index order and documents nested deeper than one level, slot assignment and `relatedTarget` in nested dispatch, `extend` members as code, and a component that declares a prop named `children`.

## The tree of a derived mount, and updates of kept nodes {#sec-annex-d-elements-rmount}

`SvelteElements/RendererMount.lean` compares the tree that a derived mount program builds on the reference store ([[ref:sec-annex-d-elements-rint]]) with the client model's DOM, and derives the program of an update that keeps every node from the instances before and after `SvelteRender.update`, run on the store that the mount left. `SvelteElements/AxiomsRendererMount.lean` has a `#guard_msgs` for each of its 35 theorems, all with the standard axioms only.

- **The client's DOM as renderer trees.** `aOfTreeL` maps the forest of `SvelteRender.render` to the trees that `Store.view` shows: texts, and elements with the attributes that their `setAttribute` calls leave (`setAll`), without the markup of `{@html}`, which is an early error in a custom renderer component ([[ref:html-tag.custom-renderer]]). `aT` is the same for a template (`TNode`).
- **The invariant of a mount** (`Mounted`): the parent shows its old children followed by the new top-level nodes. Every node that existed before, other than the parent, is unchanged. The new nodes lie in a fresh range that is closed under children, and each new top-level node shows its tree.
- **The layout of a template** (`Lays`, `LaysL`): each node of the template is at the position that the mount program allocated for it, a text node with its text or an element with its name, the attribute value of each name that its `setAttribute` calls leave, and as children the positions of its children. The mount program establishes it, and the update program needs it: it addresses the nodes that the mount created.
- **The update program** (`updTL`): for the template of the instances before an update and the template after it, when they have the same shape (`sameL`: texts at the places of texts, elements of the same name at the places of elements), `setText` with the new text on each text node ([[ref:renderer.tree.text-update]]) and `attrPatch` of [[ref:sec-annex-d-elements-rint]] on each element (`setAttribute` for each new attribute, `removeAttribute` for the names that are gone, [[ref:renderer.attr.nullish]]). It creates, inserts and removes no node.

### Theorems {#sec-annex-d-elements-rmount-theorems}

- `mountNode_ref`, `mountList_ref` ([[ref:renderer.mount.target]], [[ref:renderer.tree.elements]], [[ref:renderer.tree.text]]): for every template, the program `mountList` run on the reference store, into an element or fragment `p` and with an `ok` outcome for each listener, reaches its continuation in a state that satisfies `Mounted`, with the trees `aTL` of the template, and in which the template is laid out (`LaysL`).
- `aT_tOfInstL`: the template compiled from instances of the client model (`tOfInstL`) has the trees of their view, `aOfTreeL (Inst.viewL is)`.
- `mount_store_render`: for the instances that `SvelteRender.mount` creates for a fragment, the derived mount program leaves `p` with its old children followed by top-level nodes that show, in order, the DOM forest that `SvelteRender.render` gives for the fragment, and every other existing node unchanged:

  ```lean
  theorem mount_store_render {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (g n : Nat)
      (path : List Nat) (sc : SvelteRender.Scope W) (ns : List SvelteRender.RNode)
      (is : List (SvelteRender.Inst W)) (hm : SvelteRender.mount P C g n path sc ns = .ok is)
      (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
      (r : Rec Nat String) (hp : B.1 p = some r) (hpk : r.kind.type = .element ∨ r.kind.type = .fragment)
      (hpl : p < len) (hf : Fresh B.1 len) :
      ∃ (B' : XRef String) (trees : List (SvelteRender.Tree W)),
        SvelteRender.render P C n sc ns = .ok trees ∧
        execRefX (mountList p (tOfInstL is) len k) B len
            (List.replicate (evNT.evNL (tOfInstL is)) .ok ++ τ) =
          execRefX (k (len + sizeL (tOfInstL is))) B' (len + sizeL (tOfInstL is)) τ ∧
        B'.1 p = some { r with children := r.children ++ topsL (tOfInstL is) len } ∧
        (∀ x, x < len → x ≠ p → B'.1 x = B.1 x) ∧
        ∃ d, ∀ f, d ≤ f → (topsL (tOfInstL is) len).mapM (B'.1.view f) = some (aOfTreeL trees)
  ```

- `setAll_nodup`: when the names of an attribute list are distinct (`attrsOf_nodup` of [[ref:sec-annex-d-elements-rint]]), the attributes that `setAttribute` leaves are the list itself. `getAttr_setAll`: in any case, the value that they leave for a name is that of its last occurrence.
- `attrPatch_ref'` ([[ref:attr.runtime.update]], [[ref:renderer.attr.nullish]]): `attrPatch x old new`, on an element that shows the values that the `setAttribute` calls of `old` leave, makes it show those of `new`, without assuming distinct names.
- `updT_ref`, `updTL_ref` ([[ref:renderer.tree.text-update]], [[ref:markup.expression-tag.update]], [[ref:attr.runtime.update]]): when a template is laid out and the new one has the same shape, the update program runs to its continuation with the new template laid out at the same positions, every node outside its range unchanged and the listeners unchanged.
- `lays_view`, `laysL_view`: a laid-out template shows its trees, up to the order of attributes (`AEq`: the same texts, names and nesting, and the same value for each attribute name).
- `mount_update_store_render` ([[ref:renderer.tree.text-update]], [[ref:markup.expression-tag.update]], [[ref:attr.runtime.update]], [[ref:sec-effects]]): an invariant of the store over a mount followed by an update. Let `SvelteRender.mount` create `is` in scope `sc₀`, with no boundary showing its `failed` snippet, and `SvelteRender.update` give `is'` in scope `sc₁`, keeping every node (`sameL`). Then the mount program of `is` followed by the update program from `is` to `is'` leaves `p` with its old children followed by the top-level nodes of the mount, every other existing node unchanged, and the top-level nodes showing the DOM forest that `SvelteRender.render` gives in `sc₁`, up to the order of attributes. The proof goes through `update_after_mount` of [[ref:sec-annex-d-render]], so the new state is that of the client model, not a program chosen in the statement:

  ```lean
  theorem mount_update_store_render {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
      (g₀ g₁ n : Nat) (path : List Nat) (sc₀ sc₁ : SvelteRender.Scope W) (ns : List SvelteRender.RNode)
      (is is' : List (SvelteRender.Inst W))
      (hm : SvelteRender.mount P C g₀ n path sc₀ ns = .ok is) (hh : SvelteRender.Inst.healthyL is = true)
      (hu : SvelteRender.update P C g₁ n path sc₁ ns is = .ok is')
      (hs : sameL (tOfInstL is) (tOfInstL is') = true)
      (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
      (r : Rec Nat String) (hp : B.1 p = some r) (hpk : r.kind.type = .element ∨ r.kind.type = .fragment)
      (hpl : p < len) (hf : Fresh B.1 len) :
      ∃ (B' : XRef String) (trees : List (SvelteRender.Tree W)),
        SvelteRender.render P C n sc₁ ns = .ok trees ∧
        execRefX (mountList p (tOfInstL is) len
            (fun len' => updTL (tOfInstL is) (tOfInstL is') len (k len'))) B len
            (List.replicate (evNT.evNL (tOfInstL is)) .ok ++ τ) =
          execRefX (k (len + sizeL (tOfInstL is))) B' (len + sizeL (tOfInstL is)) τ ∧
        B'.1 p = some { r with children := r.children ++ topsL (tOfInstL is') len } ∧
        (∀ x, x < len → x ≠ p → B'.1 x = B.1 x) ∧
        ∃ d, ∀ f, d ≤ f → ∃ ts, (topsL (tOfInstL is') len).mapM (B'.1.view f) = some ts ∧
          AEqL ts (aOfTreeL trees)
  ```

### Generated tests {#sec-annex-d-elements-rmount-tests}

`tools/lean-elements-rmount-run.lean` reads two values of a state variable `s` and a fragment in prefix form. It mounts the fragment with `SvelteRender.mount` and the tiny oracle in the first state, runs `mountList` on the reference store into a fragment that already has a child `pre`, updates the instances with `SvelteRender.update` in the second state, checks `sameL`, and runs `updTL` after the mount program. It prints the store's tree after the mount and after the update, and `aOfTreeL` of `SvelteRender.render` in each state. `node tools/gen-lean-elements-rmount-tests.js` checks that the store equals the client model in both states (`mount_store_render`, `mount_update_store_render`; the JSON sorts attributes by name), then writes `mount-NNN` into `tests/suite/90-formal-elements-rmount/` (seed 1, 12 tests, client only, registered in `tools/check-lean-tests.js` as `elements-rmount`).

Each test has a custom renderer component with a state variable `s` and random elements (names with upper-case letters, `-` and `:`, such as `myEl`, `ns:Leaf`, `a-B`), static and expression attributes (String values, and in some tests values that are `null` in one of the two states), texts with expression tags, and `#if` and `#each` blocks. The test inserts an element `pre` into a fragment, mounts the component into it with a renderer that is the node store, and compares the tree, without the comments that the implementation creates as markers but with any empty text, with the model's. It then sets `s`, compares the tree with the model's tree after the update, and checks that the text and element nodes are the same objects as before ([[ref:renderer.mount.target]], [[ref:renderer.tree.elements]], [[ref:renderer.tree.text]], [[ref:renderer.tree.text-update]], [[ref:renderer.tree.markers]], [[ref:renderer.attr.text-value]], [[ref:renderer.attr.name-case]], and [[ref:renderer.attr.nullish]] for the tests with `null` values). All 12 pass against `svelte` 5.59.2, and so do seeds 2 and 3 with `--count 30` (60 tests). No `svelte` defect was found.

### Not proved, and simplifications {#sec-annex-d-elements-rmount-not-proved}

- **Markers.** The store of the model has no marker comments: the derived template has none, and the tests leave out the comments that the implementation creates. Where the implementation places its markers is not compared; that it creates no empty texts or extra elements as markers is only tested.
- **Values.** Attribute values are the client model's Strings, so the tree is compared only for String values ([[ref:renderer.attr.value-as-is]]). The model's mount fails on another value (`k={3}`), and the generated tests use String and `null` values only. `{@html}` is left out of the tree.
- **Updates.** The update program covers updates that keep every node (`sameL` of the templates before and after, a hypothesis of `mount_update_store_render` that the front end checks): kept texts and the attributes of kept elements, also inside blocks that keep their branch and items. The update of a block that creates, moves or removes nodes (a branch switch, an added, moved or removed each item) and its destruction are not programs. The tree after an update is compared up to the order of attributes, which the store keeps in the order of the calls. The program calls `setAttribute` for every attribute of the new list, also for unchanged values, which is implementation-defined for custom renderers. Hydration and boundary programs remain the hand-written ones of [[ref:sec-annex-d-elements-rext-store]].
- **Listeners.** Each listener's outcome is `ok`; the tree after an exception of a renderer operation is that of [[ref:sec-annex-d-elements-rext]], not compared with the client model. The update program adds and removes no listener.
- **Tags of `svelte:element`.** The client model lowercases the tag of `svelte:element` (`normTag`), as for the DOM, which would contradict [[ref:renderer.tree.elements]] for a custom renderer. The generated tests use no `svelte:element`.

## Updates of blocks that create, move and remove nodes {#sec-annex-d-elements-rblocks}

[[ref:sec-annex-d-elements-rmount]] derives update programs only for updates that keep every node. This part derives, from the instances of the client model ([[ref:sec-annex-d-render]]), the program of any update of `SvelteRender.update`: branch switches of `#if` ([[ref:if.update.switch]]), items of `#each` that are added, removed or reordered, keyed or not ([[ref:each.unkeyed.positional]], [[ref:each.keyed.reuse]], [[ref:each.keyed.order]]), the fallback of `#each` ([[ref:each.fallback]]) and `#key` ([[ref:key.change]]), all through the renderer ([[ref:renderer.construct.blocks]], [[ref:renderer.construct.keyed-each]]). Branches of `#await`, a new element of `svelte:element`, and the content of components, render tags and boundaries are derived the same way, since the program is computed from the instances. The theorems are invariants of the store over every run of a mount followed by any number of updates, related to the client model in the state of the last update.

Files (in `formal/lean/SvelteElements/`): `RendererBlocks.lean` (definitions), `RendererBlocksStore.lean` (layouts and store lemmas), `RendererBlocksProofs.lean` (the update program), `RendererBlocksRun.lean` (runs and the client model), `RendererBlocksKeep.lean`, `RendererBlocksKeepMount.lean` and `RendererBlocksKeepUpdate.lean` (what the client model keeps), `RendererBlocksKeepStore.lean` (kept nodes keep their store nodes), `RendererBlocksArray.lean` (the array store of the test generator). `AxiomsRendererBlocks.lean` has 72 `#guard_msgs` checks and `AxiomsRendererBlocksKeep.lean` 67, one for each theorem; every theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`.

### Definitions {#sec-annex-d-elements-rblocks-defs}

- `INode` is a text or element node of the client model's template with its node id (`iOfInstL`, the template `tOfInstL` of [[ref:sec-annex-d-elements-rmount]] with the ids of `SvelteRender.Inst`; `stripL_iOfInstL`). An id is the generation of the mount or update that created the node and its path, so a node that an update creates has the generation of that update (`SvelteRender.reach_fresh`).
- `PN` is a node of a layout: an `INode` with its position in the store. `pnOfL ts len` lays a template out contiguously from the variable `len`, as `mountList` allocates it. `LaysPL st p pns` says that the store shows the layout under the parent `p`: each node has its kind, its text or attributes (up to the order of attributes), its children in order and its parent.
- `updL p avail news len k` is the update program of a list of siblings. For each new node in order, `pick` takes the first available old node with the same id and the same kind and name (`compat`). If there is one, `patchP` updates it (`setText` of the new text, `attrPatch` of the attributes, `updL` of its children) and the program inserts it at the end of `p` (`insert p x none`); otherwise `mountNode` creates the new node and its subtree and inserts it at the end of `p`. Finally `removeAll` removes the old nodes that no new node took. `resL` gives the new layout and variable count, `evL` the number of listeners that the program adds.
- `runProg p first rest len k` is the mount program of the first template (`mountList`) followed by the update programs of the templates in `rest`, each from the layout that the previous one left. `CRun` is the reachability relation of the client model: a `SvelteRender.mount`, followed by any number of `SvelteRender.update` with increasing generations, in any scopes.
- `WT` is `SvelteRender.WF` with the tag of each element: an element has the tag of its node of the core language, and the element of `svelte:element` the tag `normTag` of its current tag ([[ref:markup.element.create]], [[ref:svelte-element.tag-same]]).
- `MatchL G olds news` says that every node of the template `news` whose id is in `G` has a node of the same id, kind and name among the old siblings `olds`, whose children match its children, and that a node whose id is not in `G` has no descendant with an id in `G`.
- `AStore` keeps the records of a store in an array, with the operations of `Store`, and `execA` runs the operations of mount and update programs on it.

### Theorems {#sec-annex-d-elements-rblocks-theorems}

- `mountP_ref`, `mountPL_ref` ([[ref:renderer.tree.elements]], [[ref:renderer.tree.text]]): a mount program lays its template out at `pnOfL`, with the existing nodes below `len` unchanged and the store fresh after the new variables.
- `removeAll_ref`: removing a list of children of `p` leaves `p` with its other children and changes no other node below `len`.
- `patchP_ref`, `updL_ref` (mutual; [[ref:renderer.tree.text-update]], [[ref:attr.runtime.update]], [[ref:renderer.attr.update]]): on a store that shows a layout `avail` of the children of `p`, after children `pre` and before children `dn`, the update program to `news` runs to its continuation and leaves `p` with the children `pre ++ dn` followed by the positions of the new layout, which the store shows with the ids of `news` (`iOfL = news`); every other node below `len` and outside `avail` is unchanged; the store is fresh after the new variable count; the positions are distinct and are old positions or new variables; and every node of the new layout is either an old node of `avail` or a new variable.
- `Inv`: the invariant of the store under the parent `p`: `p` has its first children `pre` followed by the positions of a layout `pns` that the store shows, with distinct positions between a base and `len`, and the store is fresh after `len`. `inv_mount`, `inv_upd` and `chain_ref`: the mount program establishes it, and each update program keeps it.
- `run_client_store` ([[ref:renderer.mount.target]], [[ref:renderer.construct.blocks]]): for every reachable state `cur` of the client model (`CRun`), `runProg` of its mount and updates leaves `p` with its old children followed by the top-level nodes of the layout, every other existing node unchanged, and the store showing the client model's DOM of `cur` (`aOfTreeL (Inst.viewL cur)`), up to the order of attributes.
- `run_update_store_render`: the same after one more update in scope `sc`, with the client model's `render` in `sc` in place of the view, when no boundary of `cur` shows its `failed` snippet:

  ```lean
  theorem run_update_store_render (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat)
      (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat) (first cur cur' : List (SvelteRender.Inst W))
      (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
      (hh : SvelteRender.Inst.healthyL cur = true) (hlt : g < g') (sc : SvelteRender.Scope W)
      (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
      (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
      (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
      (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
      (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
      ∃ (B' : XRef String) (len' : Nat) (pns : List PN) (trees : List (SvelteRender.Tree W)),
        SvelteRender.render P C n sc ns = .ok trees ∧
        execRefX (runProg p (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len k) B len
          (List.replicate (evRun (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len) .ok ++ τ) =
            execRefX (k len') B' len' τ ∧
        B'.1 p = some { rp with children := pre ++ pns.map PN.pos } ∧
        (∀ y, y < len → y ≠ p → B'.1 y = B.1 y) ∧
        ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (B'.1.view f) = some ts ∧ AEqL ts (aOfTreeL trees)
  ```

- `upd_new_nodes_new` ([[ref:if.update.switch]], [[ref:key.change]], [[ref:each.keyed.insert]]): in a reachable state of the client model, an update program creates a new store node for every node that the client model creates (those with the generation of the update), and every node of the new layout that existed in the store before is a node of the old layout. The converse, that the nodes the client model keeps keep their store nodes, is `upd_keeps`.
- `resL_keeps`: among the top-level siblings, when the old ones have distinct ids and so do the new ones, a new node that is compatible with an old one is laid out at the old node's position. It is superseded by `resL_keep`, which covers every depth.
- `reach_inv` and `reach_update_match` (`RendererBlocksKeepUpdate.lean`; [[ref:markup.element.create]], [[ref:markup.expression-tag.update]], [[ref:if.update.same-branch]], [[ref:key.same]], [[ref:each.keyed.reuse]], [[ref:each.unkeyed.positional]], [[ref:svelte-element.tag-same]], [[ref:component.props.live]]): when the oracle's SameValueZero is symmetric and transitive, every instance that a run of the client model reaches is `WT` and the ids of its DOM nodes are distinct, and an update of a greater generation keeps each node it keeps among the same siblings, with the same kind and tag: `MatchL (Inst.idsL cur) (iOfInstL cur) (iOfInstL cur')`. The proof is by induction on `mount` and `update` (`mNode_k`, `uNode_k`): new nodes have the generation of the update and paths below the node that creates them, so they are distinct; the items of a keyed `#each` that reuse an old item reuse different items, because the new keys are pairwise not SameValueZero ([[ref:each.key.duplicate]]).
- `resL_keep` (`RendererBlocksKeepStore.lean`): when the ids of the old layout are distinct, so are those of the new template, and the new template is matched in the old one (`MatchL G`), every node of the new layout, at any depth, whose id is in `G` has the id and store node of a node of the old layout.
- `upd_keeps` and `run_update_keeps` ([[ref:renderer.construct.keyed-each]], [[ref:each.keyed.reuse]], [[ref:each.unkeyed.positional]], [[ref:if.update.same-branch]], [[ref:key.same]], [[ref:markup.expression-tag.update]], [[ref:if.update.switch]], [[ref:key.change]], [[ref:each.keyed.insert]]): for every run of the client model followed by an update of a greater generation, the program of the whole run leaves the store with the invariant before and after the last update, and each node of the last layout, at any depth, keeps the id and store node of its old node exactly when the client model kept it, and has a store node that did not exist before exactly when the client model created it:

  ```lean
  theorem run_update_keeps (P : SvelteRender.Prog) (C : SvelteRender.RCtx W)
      (HSV : ∀ a b, C.sameValueZero a b = true → C.sameValueZero b a = true)
      (HTR : ∀ a b c, C.sameValueZero a b = true → C.sameValueZero b c = true → C.sameValueZero a c = true)
      (n : Nat) (path : List Nat) (ns : List SvelteRender.RNode) (g g' : Nat)
      (first cur cur' : List (SvelteRender.Inst W)) (ups : List (List (SvelteRender.Inst W)))
      (hr : CRun P C n path ns g first ups cur) (hlt : g < g') (sc : SvelteRender.Scope W)
      (hu : SvelteRender.update P C g' n path sc ns cur = .ok cur')
      (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
      (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
      (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
      (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
      ∃ (B1 B2 : XRef String) (len1 : Nat) (pns : List PN),
        execRefX (runProg p (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len k) B len
          (List.replicate (evRun (iOfInstL first) ((ups ++ [cur']).map iOfInstL) len) .ok ++ τ) =
          execRefX (k (resL pns (iOfInstL cur') len1).2) B2 (resL pns (iOfInstL cur') len1).2 τ ∧
        Inv B1.1 p rp pre len len1 pns ∧ iOfL pns = iOfInstL cur ∧
        Inv B2.1 p rp pre len (resL pns (iOfInstL cur') len1).2 (resL pns (iOfInstL cur') len1).1 ∧
        iOfL (resL pns (iOfInstL cur') len1).1 = iOfInstL cur' ∧
        (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∈ SvelteRender.Inst.idsL cur →
          q ∈ idPosL pns ∧ B1.1 q.2 ≠ none) ∧
        (∀ q ∈ idPosL (resL pns (iOfInstL cur') len1).1, q.1 ∉ SvelteRender.Inst.idsL cur →
          q.1.1 = g' ∧ B1.1 q.2 = none ∧ B2.1 q.2 ≠ none)
  ```

- `execA_sound` (`RendererBlocksArray.lean`): when `execA` runs a program to completion on an array store, `execRefX` runs it to completion on the store that the array stands for (`AStore.toStore`), with the same number of variables, and leaves the store that the resulting array stands for.

### Generated tests {#sec-annex-d-elements-rblocks-tests}

`tools/lean-elements-blocks-run.lean` reads states of a variable `s` and a fragment in prefix form with texts, elements, `#if`, `#each` with a fallback, keyed `#each` and `#key`. It mounts the fragment with `SvelteRender.mount` and the tiny oracle in the first state, and updates it with `SvelteRender.update` in each later state. It runs `mountList` and then `updL` of each update on a store with a fragment that already has a child `pre`, and prints, for each step, the store's tree, `aOfTreeL` of the client model's view, for each text and element node in document order the index of the store node before the update (or that it is new), and the requirements that the step exercises. The programs run with `execA` on `AStore`, which computes what `execRefX` computes (`execA_sound`); `execRefX` on the model's function stores, evaluated by `lean --run`, takes time exponential in the number of operations. The requirements of a step are read from the client model's instances before and after it: a kept text whose data changes, a kept element whose attributes change, an `#if` that keeps or switches its branch, an unkeyed `#each` that keeps, adds or removes positions, a keyed `#each` that reuses, inserts, removes or reorders items, the fallback of an `#each` shown or removed, a `#key` whose key stays or changes; blocks inside content that the step creates are not counted. `node tools/gen-lean-elements-blocks-tests.js` checks that the store's tree equals the client model's in every step, and that a node is new exactly when the model creates it (`upd_keeps`). It then writes `run-NNN` into `tests/suite/90-formal-elements-blocks/` (seed 1, 12 tests, client only, registered in `tools/check-lean-tests.js` as `elements-blocks`).

Each test mounts a custom renderer component with `s` in its first state into a fragment after an element `pre`, sets `s` three times, and after each step compares the tree (without the marker comments) with the model's, and checks that each node that the model keeps is the same object as before and each node that the model creates is not one of the previous nodes. It cites [[ref:renderer.mount.target]], [[ref:renderer.tree.markers]], [[ref:renderer.construct.blocks]], [[ref:renderer.tree.elements]] and [[ref:renderer.tree.text]] when its trees have elements and texts, and the requirements that its steps exercise. All 12 pass against `svelte` 5.59.2, and so do seeds 2 to 5 with `--count 40` (160 tests). Seeds 6 and 7 with `--count 40` find a `svelte` defect: three tests fail with `TypeError: Cannot read properties of null (reading 'start')` in `move` of `each.js` when the list of an `#each` whose else fragment is empty (`{:else}{/each}`) becomes non-empty, which violates [[ref:each.fallback]]. The same happens in DOM mode, so it is not specific to custom renderers; it is sveltejs/svelte#19307, fixed by sveltejs/svelte#19321 after 5.59.2 ([[ref:sec-annex-f-each-empty-else]]).

### Not proved, and simplifications {#sec-annex-d-elements-rblocks-not-proved}

- **Order of calls.** The program inserts every kept node again at the end of its parent, in the new order, and removes the old nodes that are not kept after the new ones are placed. The reference moves only the nodes that change place and removes the content of a branch before it creates the new one. The sequence of renderer calls is implementation-defined for custom renderers; the theorems are about the tree and the identity of nodes after each update, not about the calls.
- **Identity.** The program keeps a node only among its siblings (`pick` among the children of the same parent). `reach_update_match` proves that the client model never keeps a node under another parent, so nothing is lost. The theorems of identity (`reach_inv`, `upd_keeps`, `run_update_keeps`) assume that the oracle's SameValueZero is symmetric and transitive, as SameValueZero of ECMAScript is; the oracle is a parameter, and the condition is a hypothesis of the theorems, not an axiom. Without it, the client model could reuse one item of a keyed `#each` for two new keys.
- **Markers.** As in [[ref:sec-annex-d-elements-rmount-not-proved]], the store has no marker comments and the tests leave them out.
- **`{@html}`.** The nodes of an HTML tag are left out of the template (`iOfInst` of `.raw` is empty), so they are neither mounted nor compared, as in [[ref:sec-annex-d-elements-rmount-not-proved]].
- **Values and listeners.** Attribute values are the client model's Strings. Listeners of kept elements are not updated, and each outcome of `addListener` is `ok`. The program calls no `removeEventListener` for the listeners of removed nodes, which is what [[ref:renderer.event.no-remove-on-destroy]] requires.
- **Boundaries.** `run_update_store_render` assumes that no boundary of the instances before the last update shows its `failed` snippet (`SvelteRender.reach_view`); the theorems of identity do not.
- **Not covered.** Transitions; `svelte:element` keeps the client model's lowercased tag (`normTag`), which would contradict [[ref:renderer.tree.elements]] for a custom renderer; components and snippets across renderers; spreads; hydration and boundary programs (still the hand-written ones of [[ref:sec-annex-d-elements-rext-store]]); connections; and the two sides of a crossing in one theorem. The generated tests use no `#await`, `svelte:element`, component, render tag or boundary.

## The listener trace with capture and once, and re-creations {#sec-annex-d-elements-r1920b}

`SvelteElements/R1920BTrace.lean` runs the programs with `once` of [[ref:sec-annex-d-elements-r19]] (`ostep`) and records a trace `otrace` whose events keep what `xtrace` of [[ref:sec-annex-d-elements-ce-int]] forgets: every addition with its `capture` and `once` flags, every removal with its `capture` flag, every creation with the registrations of the new instance, every destruction, and every DOM event and component event with the listeners it called (`OEv`). `SvelteElements/R1920BRegs.lean` reads from the same trace the listener state of every reached state (`tstate`: [[PendingListeners]], the registrations and whether an instance exists, by `addL`, `removeReq`, `createE` and the destruction of sec-host-disconnected step 2). `SvelteElements/AxiomsR1920B.lean` has a `#guard_msgs` for each of the 28 theorems of the two files, all with the standard axioms only.

### Theorems {#sec-annex-d-elements-r1920b-theorems}

- **The trace is a record of the existing runs.** `otrace_orun`: a run of `otrace` ends in the final state of `orun` on the same program, and the calls recorded by its DOM and component events are, in order, those that `orun` reports. `otrace_xtrace`: with the flags forgotten and the events dropped (`proj`), the trace is `xtrace` of the program without `once` and without events (`xops`), which [[ref:sec-annex-d-elements-ce-int]] runs on the composed host. These two are bookkeeping, not requirements.
- **Component events read the trace** (`comp_calls`; [[ref:sec-addcomponenteventlistener]] step 1, [[ref:ce.event.dispatcher]], [[ref:ce.event.dispatcher-not-dom]]). For every program from a new element, with additions with or without `capture` and `once`, removals, DOM events, component events, connections, disconnections and re-creations, every component event of the trace called exactly `dispatchC` of the listener state that the trace before it determines once the flags are forgotten and the events dropped. The trace keeps `capture` and `once`, and this proves that they do not change which listeners a component event calls; a DOM event that removes a `once` listener (DOM inner invoke step 2.5) is not a `removeEventListener`.
- **What the requirements fix for every instance, re-created ones included.** These hold for every creation, without the restrictions of `comp_fire` and `once_comp_called` of [[ref:sec-annex-d-elements-r19]] (no destruction, no duplicate addition):

  ```lean
  theorem added_after_called ... (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
      (he : r.2 = a ++ .cre R :: mid ++ .add t l c o :: mid2 ++ .comp t calls :: suf)
      (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hrem : ∀ c', OEv.rem t l c' ∉ mid2) :
      l ∈ calls

  theorem removed_not_called ... (h : otrace C O tpl css (OHost.new cfg st) [] os = .ok r)
      (he : r.2 = a ++ .cre R :: mid ++ .rem t l c :: mid2 ++ .comp t calls :: suf)
      (hd : OEv.des ∉ mid) (hd2 : OEv.des ∉ mid2) (hadd : ∀ c' o', OEv.add t l c' o' ∉ mid2)
      (hdup : ((a ++ .cre R :: mid).flatMap proj).count (.add (t, l)) ≤ 1) : l ∉ calls
  ```

  `added_after_called` is the last sentence of [[ref:ce.event.dispatcher]] ("listeners added after its creation are called"), for any `capture` and `once` and whatever DOM events lie in between. `removed_not_called` is [[ref:ce.event.remove]] for every instance; its hypothesis `hdup` excludes what Annex E leaves implementation-defined (several additions of one listener for one type, [[ref:sec-annex-e-custom-elements-list]]).
- **Registrations of every creation** (`once_regs_recreate`, `added_registered`). Every instance is created with `pendOf` of the trace before it: the listeners added since the previous creation and not removed since by `removeEventListener`, by (type, listener), whatever their flags; a listener added with `once` that a DOM event invoked (and DOM removed) is registered like any other (`added_registered` holds for either value of the `once` flag, and its proof does not use it). For the first creation this is what [[ref:ce.event.dispatcher]] and [[ref:ce.event.remove-before-creation]] require, and it is the content of `once_comp_called` of [[ref:sec-annex-d-elements-r19]] already. For a re-creation it is the registrations that the algorithm of [[ref:sec-host-connected]] steps 16 and 17 gives; which listeners added before a re-creation are registered is implementation-defined ([[ref:ce.event.dispatcher]], Annex E), so for re-creations these theorems prove the reference algorithm, not a requirement. They link the runs with `once` to `x_regs_recreate` of [[ref:sec-annex-d-elements-ce-int]].

### The executable and the tests {#sec-annex-d-elements-r1920b-tests}

The tests use `svelte-model elements-r19` (`orun`, whose results are the calls that `otrace` records, `otrace_orun`). `node tools/gen-lean-elements-r1920b-tests.js` writes two families into `tests/suite/90-formal-elements-r1920b/` (seed 1, 10 tests each, client only), on a legacy custom element whose export `fire(t)` dispatches a component event. It is registered in `tools/check-lean-tests.js` as `elements-r1920b`.

- `oncefirst-NNN`: before the element is connected, listeners are added with and without `capture` and `once` and DOM events are dispatched on it, so that `once` listeners are invoked and removed by DOM before the instance exists; then the element is connected (the first and only creation) and component events, DOM events and composed DOM events from its shadow tree follow, with more additions and removals. Each dispatch is compared with the model in full. This checks `added_registered` for the first creation, with `once_comp_called` and `once_dom_once` of [[ref:sec-annex-d-elements-r19]]. The programs avoid adding a listener that is still added for the type (Annex E), a removal before the creation ([[ref:sec-annex-f-ce-remove]]), one listener for two types, and re-creations.
- `recreate-NNN`: the element is connected, disconnected and connected again once or twice, with additions, removals, DOM events and component events while an instance exists, and additions and DOM events while none exists. Every listener is added at most once, and nothing is removed while no instance exists. DOM events are compared with the model in full. For a component event only what `added_after_called` and `removed_not_called` fix is compared: the listeners added after the latest creation and not removed since are called, in the model's order, and the listeners removed after the latest creation are not called. The listeners added before a re-creation are not compared (implementation-defined). The generator checks that the model's own results satisfy both theorems.

All 20 pass against `svelte` 5.59.2, and so do seeds 2 to 5 with `--count 15` (120 tests). A negative control (a wrong expected order) fails.

### Not proved, and simplifications {#sec-annex-d-elements-r1920b-not-proved}

- For re-creations, `once_regs_recreate` and `added_registered` prove the reference algorithm, not a requirement (Annex E), and the tests do not compare the listeners added before a re-creation. The tests avoid removals before a creation ([[ref:sec-annex-f-ce-remove]]) and duplicate additions (Annex E).
- `removed_not_called` needs the hypothesis that the listener was added at most once for its type before the removal (Annex E). `added_after_called` and `removed_not_called` say nothing about a removal made while an earlier instance existed and a later re-created instance: the algorithm removes the listener from [[PendingListeners]] (`removeReq`), so the model does not call it on a later re-created instance. The reference implementation (`svelte` 5.59.2) calls it there. Chapter 19 did not settle whether [[ref:ce.event.remove]] covers re-created instances or the Annex E carve-out of [[ref:ce.event.dispatcher]] applies; it now says that the carve-out applies ([[ref:ce.event.remove]] covers the calls of the instance that existed at the removal), so the case is implementation-defined, and it is neither proved as a requirement nor tested.
- The trace keeps `capture` and `once`; they are proved not to change registrations or component event calls. Their effect on DOM events (`domCalls`, `once_dom_once`) stays in [[ref:sec-annex-d-elements-r19]] and is not restated on the trace.
- The limits of [[ref:sec-annex-d-elements-r19-not-proved]] stay: `once` only for the element's own listeners, no listeners that stop the event or add or remove listeners while they run, no `passive` or `signal`.
- **Still not modelled** in chapter 19: the observability of a closed shadow root beyond parametricity, AppendStyles and the first effects as runs of the effect machine, cascades in other than index order and documents nested deeper than one level, slot assignment and `relatedTarget` in nested dispatch, `extend` members as code, and a component that declares a prop named `children`.

## Listener options, aborts, and listeners that stop the event or change listeners {#sec-annex-d-elements-r1920b-opts}

`SvelteElements/R1920BOpts.lean` extends the composed host of [[ref:sec-annex-d-elements-ext]] (`xstep`) with the options of the DOM Standard's [add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener) (an external standard, transcribed): `once`, `passive` and `signal`. A state `PHost` has the composed host, the DOM listener list of the element (`ls`, entries `DL` with type, callback, `capture`, `once`, `passive`, signal and a unique id), the aborted signals and the next id. `hadd` is [[ref:sec-host-addeventlistener]]: steps 1 and 2 (the component event registration, [[ref:sec-addcomponenteventlistener]]) ignore the options, then step 3 is the DOM algorithm: nothing is added for an already aborted signal (step 2) or a duplicate (type, callback, capture) (step 5). `hrem` is [[ref:sec-host-removeeventlistener]]; `abort k` removes the DOM listeners whose signal is `k` (step 7) and not the registration. A DOM event (`domEvent`) is the [inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) on the element as target: a clone of the capture listeners, then, unless propagation was stopped, a clone of the non-capture listeners taken after the capture phase; each listener still in the list is invoked (step 2.1), removed first if it has `once` (step 2.5), may call `preventDefault()` (ignored when `passive`, step 2.10, or when the event is not cancelable), `stopPropagation()` and `stopImmediatePropagation()` (step 2.11), and may add or remove listeners of the element while it runs (`nested`, run with `xstep`). The return value is `!canceled`. Component events (`compFire`) are `dispatchC` of the composed host. `SvelteElements/R1920BOptsAction.lean` models the `passive` and `nonpassive` actions of `svelte/legacy` ([[ref:legacy.api.passive]], [[ref:sec-legacy-modifier-functions]]) on a plain element with user listeners: `create h` adds a non-capture listener for the action's type with `passive` true or false that calls handler `h`, `rerun h` removes it and adds a new one (the reference re-runs the action's effect when `getHandler` reads changed state), and `destroy` removes it. `SvelteElements/R1920BOptsLive.lean` proves which listeners a DOM event reaches (the liveness of inner invoke, `invoke_live`, for any element) and the options that the first addition fixes; `SvelteElements/R1920BOptsActionLive.lean` proves the positive half of the actions.

### Theorems {#sec-annex-d-elements-r1920b-opts-theorems}

- **An invariant of every reachable state** (`prun_inv`, `Inv`). From a new element, for every program of connections, disconnections, additions with any options, removals, aborts, DOM events whose listeners stop the event and add or remove listeners, and component events: the keys of the DOM listener list are the DOM listener keys of the composed host, without duplicates, with distinct ids, and no entry has an aborted signal.
- **Component events are unchanged by the options** ([[ref:ce.event.dispatcher]], [[ref:ce.event.dispatcher-not-dom]], [[ref:sec-host-addeventlistener]] steps 1 and 2). The runs record the trace of [[ref:sec-annex-d-elements-r1920b]] (an addition with any options records `add t l c`, a nested addition or removal its event), and `opts_comp_calls`, `opts_added_after_called` and `opts_removed_not_called` restate `comp_calls`, `added_after_called` and `removed_not_called` for these runs, with the same hypotheses: aborts, `passive`, `once` and listeners that stop the event do not change which listeners a component event calls.
- **Plain programs are the runs of [[ref:sec-annex-d-elements-r19]]** (`prun_orun_new`): for programs without options, aborts or listener actions, `prun` ends in the state and calls of `orun`.
- **One DOM event in every reachable state** ([[ref:ce.event.dom-listener]], [[ref:sec-host-event-listeners]], DOM inner invoke):

  ```lean
  theorem opts_dom_event (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
      (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
      (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
      (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) :
      ∃ N1 N2 : List DL, q.2.2.1 = (N1 ++ N2).map (·.l) ∧
        (q.2.2.2 = false ↔ ∃ e ∈ N1 ++ N2, cn = true ∧ (act e.l).prevent = true ∧ e.passive = false) ∧
        (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧ (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
        ((∃ e ∈ N1, (act e.l).stop = true ∨ (act e.l).stopImm = true) → N2 = []) ∧
        (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
        (∀ e ∈ N1 ++ N2, Adds (pre ++ [.domFire t cn act]) e ∧ ∀ k, POp.abort k ∈ pre → e.sig ≠ some k)
  ```

  The calls are the capture listeners invoked, then the non-capture ones; the event is canceled exactly when a non-passive invoked listener called `preventDefault()` on a cancelable event; stopping propagation in the capture phase skips the non-capture listeners; nothing runs after `stopImmediatePropagation()`; every invoked listener comes from an addition of the program with its flags (`Adds`) and none has a signal aborted before. This theorem only constrains the listeners that are invoked; the next one also says which are.
- **The exact calls of one DOM event** ([[ref:ce.event.dom-listener]], [[ref:sec-host-addeventlistener]] step 3, [[ref:sec-host-removeeventlistener]] step 1; DOM invoke step 4 and inner invoke steps 2.1, 2.5, 2.10 and 2.11; `R1920BOptsLive.lean`):

  ```lean
  theorem opts_dom_exact (cfg : ShadowCfg) (st : Bool) (pre : List (POp V))
      (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] pre = .ok r)
      (t : String) (cn : Bool) (act : Nat → Act) (q : PHost V × List OEv × PRes)
      (hq : pstep C O tpl css r.1 (.domFire t cn act) = .ok q) :
      ∃ N1 N2 : List DL, q.2.2.1 = (N1 ++ N2).map (·.l) ∧
        (q.2.2.2 = false ↔ ∃ e ∈ N1 ++ N2, cn = true ∧ (act e.l).prevent = true ∧ e.passive = false) ∧
        (∀ e ∈ N1, e.t = t ∧ e.c = true) ∧ (∀ e ∈ N2, e.t = t ∧ e.c = false) ∧
        N1.Pairwise (fun a b => a.uid < b.uid) ∧ N2.Pairwise (fun a b => a.uid < b.uid) ∧
        ((∃ e ∈ N1, (act e.l).stop = true ∨ (act e.l).stopImm = true) → N2 = []) ∧
        (∀ A e B, N1 ++ N2 = A ++ e :: B → (act e.l).stopImm = true → B = []) ∧
        (∀ e ∈ N1 ++ N2, sigAborted r.1.aborted e.sig = false ∧ (e ∈ r.1.ls ∨
          (e.once = false ∧ e.passive = false ∧ e.sig = none ∧ ∃ m, NOp.add e.t e.l e.c ∈ (act m).ops))) ∧
        (∀ e ∈ r.1.ls, e.t = t → (∀ m, NOp.remove e.t e.l e.c ∉ (act m).ops) →
          (e.c = true → e ∈ N1 ∨ ∃ e' ∈ N1, (act e'.l).stopImm = true ∧ e'.uid < e.uid) ∧
          (e.c = false → e ∈ N2 ∨ (∃ e' ∈ N1, (act e'.l).stop = true ∨ (act e'.l).stopImm = true) ∨
            ∃ e' ∈ N2, (act e'.l).stopImm = true ∧ e'.uid < e.uid)) ∧
        (∀ A e' B, N1 ++ N2 = A ++ e' :: B → ∀ e ∈ r.1.ls,
          NOp.remove e.t e.l e.c ∈ (act e'.l).ops → e ∉ B) ∧
        (∀ e ∈ r.1.ls, (∀ m c, NOp.remove e.t e.l c ∉ (act m).ops) →
          (e ∈ q.1.ls ↔ ¬(e ∈ N1 ++ N2 ∧ e.once = true)))
  ```

  One list of invoked listener objects for all the clauses: each phase is in the order of the additions (`prun_ordered`: in every reachable state the list is ordered by identity, DOM add an event listener step 6 appends); every invoked object was a listener of the element whose signal is not aborted, or was added during the event by a listener (without options); **every listener of the element of the event's type that no listener of the event removes is invoked, whatever its `once`, `passive` and signal, unless a listener of its phase added before it stopped immediate propagation or, for a non-capture listener, a capture listener stopped propagation** (liveness, from `invoke_live`, the liveness of inner invoke for any element); a listener that an earlier invoked listener removed is not invoked afterwards (step 2.1); and a listener that no listener of the event removes is still in the list exactly when it was not invoked with `once` (step 2.5). A model whose events invoke nothing, or skip passive listeners or listeners with a signal, violates the liveness clause; one that removes the wrong one of two `once` listeners with the same callback violates the last clause. `opts_dom_reaches_all`: when no listener stops the event or calls `removeEventListener`, every listener of the element of the type is called.
- **Consequences for the host** ([[ref:sec-host-addeventlistener]] step 3, [[ref:ce.event.dom-listener]]; DOM preventDefault with the in passive listener flag, inner invoke steps 2.6 and 2.10). `passive_cannot_cancel_ls`: if every listener object of the element of the type that calls `preventDefault()` is passive, and no listener of the event adds one that does, `dispatchEvent` returns true. `nonpassive_cancels_ls`: on a cancelable event that invokes callback `l`, which calls `preventDefault()`, when the listener objects of the type with callback `l` are not passive, it returns false. The program-level versions `passive_cannot_cancel`, `nonpassive_cancels` and `aborted_not_called` quantify over every addition of the program (`Adds`), duplicates that DOM ignores included, and are kept as weaker corollaries. `once_removed_iff_invoked` is the last clause of `opts_dom_exact` with its own list; the clause of `opts_dom_exact` fixes the list for all listeners at once.
- **The options of the first addition** (DOM add an event listener steps 5 and 7, [[ref:sec-host-addeventlistener]] step 3, [[ref:sec-host-removeeventlistener]] step 1). `first_add_wins`: in every reachable state without a listener of a (type, callback, capture), after an addition with a signal that is not aborted followed by any additions (of the same triple with other options too) and component events, the element has exactly one listener of the triple, with the `once`, `passive` and signal of the first addition; so a listener added `passive` and then again without `passive` stays passive, and one added with a signal and then again without stays removed by an abort of that signal. `readd_survives_abort`: after an addition with signal `k`, a removal, an addition without a signal and `abort()` of `k`, the element has a listener of the triple without a signal (an abort removes only the listener object that was added with it).
- **The actions of `svelte/legacy`** ([[ref:legacy.api.passive]], [[ref:sec-legacy-modifier-functions]]; `R1920BOptsAction.lean` and `R1920BOptsActionLive.lean`, every program of user additions and removals, creations, re-runs, destructions and DOM events). `action_listener_present`: while the action exists the element has exactly one listener of the action, for the action's type, non-capture, without `once`, with `passive` true (`passive`) or false (`nonpassive`), whose callback calls the current handler (`aact`). `action_listener_called`: a DOM event of the action's type calls it unless a capture listener stopped propagation or a listener before it stopped immediate propagation. `destroyed_not_called`: when the action does not exist, a DOM event calls no handler. `passive_action_cannot_cancel`: with `passive`, if the event is canceled, an invoked user listener object that is not passive called `preventDefault()` on a cancelable event (the action's own listener never cancels). `nonpassive_action_cancels`: with `nonpassive`, if the action's current listener is called and its handler calls `preventDefault()` on a cancelable event, the event is canceled. `rerun_last` (the reference's behaviour, which [[ref:legacy.api.passive]] does not require, see the findings): after a re-run the action's listener is the last of the list, with the new handler; it follows from the definition of the re-run with `AInv` for freshness.

### The executable and the tests {#sec-annex-d-elements-r1920b-opts-tests}

`svelte-model elements-opts` ([[ref:sec-annex-d-core-executable]]) runs `prun` (`kind: "host"`) and `arun` (`kind: "action"`). `node tools/gen-lean-elements-opts-tests.js` writes two families into `tests/suite/90-formal-elements-opts/` (seed 1, 10 tests each, client only). It is registered in `tools/check-lean-tests.js` as `elements-opts`.

- `host-NNN`: a legacy custom element with an export `fire(t)` that dispatches a component event; before and after it is connected, listeners are added with random `capture`, `once`, `passive` and `signal` (an `AbortController` per signal), signals are aborted, listeners are removed, DOM events are dispatched with `cancelable` random and listeners that call `preventDefault()`, `stopPropagation()`, `stopImmediatePropagation()` or add or remove listeners of the element, and component events are fired. The calls of each event and the return value of `dispatchEvent` are compared with the model.
- `action-NNN`: a runes component with `<div use:passive={[type, () => handlers[n]]}>` (or `nonpassive`, `type` one of `x`, `wheel` and `touchstart`) inside `{#if show}`, where the test changes `n` (a re-run of the action's effect) and `show` (destruction) through the prop callbacks `set_n` and `set_show`, with user listeners added by the test with or without `passive`; every program starts with a user listener added after the creation, a DOM event, a re-run and a DOM event whose new handler calls `preventDefault()`. DOM events on the `div` are compared like above; after the first re-run the listeners called are compared as a set and no listener stops the event, because [[ref:legacy.api.passive]] does not say where the action's listener is among the element's listeners then (see the findings). The tests cite [[ref:legacy.api.passive]] and [[ref:sec-legacy-modifier-functions]] only: they use the actions, not the `on:` modifiers.

All 20 pass against `svelte` 5.59.2 (`node tests/harness/run.js tests/suite/90-formal-elements-opts`), and so do seeds 2 to 4 with `--count 15` (90 tests). The default passive value of `wheel` and `touchstart` applies only to the window, the document and the body, so on the `div` the explicit `passive: false` of `nonpassive` and the default agree; the tests check that `nonpassive` cancels and `passive` does not for these types too.

### Findings {#sec-annex-d-elements-r1920b-opts-findings}

- [[ref:legacy.api.passive]] does not say when `getHandler` is called, or what happens when the state it reads changes. The reference (5.59.2) calls it in a `pre` effect (`user_pre_effect(() => on(node, type, getHandler() ?? noop, { passive }))`), so a change of what `getHandler` reads removes the listener and adds a new one at the end of the node's listener list: a listener added later by the user is then called before the action's. Evidence: a `div` with `use:passive={['x', () => hs[n]]}` and a listener added in `onMount` logs `a, other` before `n++` and `other, b` after. The model follows the reference (`rerun_last`) but this is not a requirement, and the generated tests compare the listeners called after a re-run as a set. Neither is `?? noop` for a `getHandler` that returns `undefined`.
- [[ref:sec-host-addeventlistener]] steps 1 and 2 register the listener for component events whatever its options, so `once`, `signal` and even a signal that is already aborted remove or skip only the DOM listener; component events still call such a listener (`opts_comp_calls`, and the tests `host-001` and `host-004`, where component events call listeners whose signal was aborted). `svelte` 5.59.2 does this. The specification states it only through the steps; whether it is intended may deserve a note in [[ref:sec-host-addeventlistener]].
- No defect of `svelte` was found in this area.

### Not proved, and simplifications {#sec-annex-d-elements-r1920b-opts-not-proved}

- Only the element's own listeners at the target are modelled: no propagation through ancestors or shadow trees with options, no `once` or `signal` on other nodes, slot assignment and `relatedTarget` as in [[ref:sec-annex-d-elements-r19-not-proved]].
- Listeners that run during an event add or remove listeners only without options; they do not abort signals or dispatch events.
- The default value of `passive` for `touchstart`, `touchmove`, `wheel` and `mousewheel` on the window, the document and the body is not modelled (always false); the element is never one of those, so the clause of [[ref:legacy.on.modifier.nonpassive]] about such types is not formalized.
- The action model is a separate plain element; it is not connected to the effect machine, the re-run is an operation of the program (the effect that the reference re-runs is not modelled), and a `getHandler` that returns `undefined` is not modelled.
- The liveness clause of `opts_dom_exact` is about the listeners of the element before the event that no listener of the event removes; for a listener added during the event, only that it may be invoked (by the non-capture phase) is stated, through the provenance clause.
- The tests keep the restrictions of [[ref:sec-annex-d-elements-r1920b-tests]]: one connection, every (type, listener) added at most once, nothing removed before the creation (Annex E, [[ref:sec-annex-f-ce-remove]]).

## Props definition, attribute names, conversions and the props record {#sec-annex-d-elements-pkg-19-03}

The files `SvelteElements/Pkg19CustomElements03*.lean` extend the host of `Host.lean` (with step 9 of [[ref:sec-host-connected]] from `Full/Class.lean` and the assignments of the component from `Full/Own.lean`) in three ways. String.prototype.toLowerCase is a parameter `low`, an oracle of ECMA-262; the lowercasing that `setAttribute` does in an HTML document stays ASCII only. Declared props can be bindable, and the mode of the component is a parameter: `PHost.bound` lists the props of the instance whose assignment writes the props record ([[ref:ce.prop.record]]), the bindable declared props that the record has when the instance is created (step 2 of [[ref:sec-initializeprop]]). A local assignment to a prop with `$bindable()` stores MaybeProxy of the value (`localV`, step 3 of [[ref:sec-writepropreference]]), where MaybeProxy is a parameter.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements03.lean` | `observedL`, `propNameL`, `PComp`, `PHost`, the operations `changeAttr`, `setPropP`, `assignP`, `createP`, `settleP`, `flushSyncP`, and programs (`PStep`, `runP`) |
| `Pkg19CustomElements03Names.lean` | theorems on the props definition, observed attributes, PropNameForAttribute and ConvertHostValue |
| `Pkg19CustomElements03Proofs.lean` | attribute changes, creations, property writes |
| `Pkg19CustomElements03Record.lean` | the props record over programs (`Life`, `prop_record`), Boolean props |
| `Pkg19CustomElements03Settle.lean` | the same from a connection to the end of its microtasks |
| `Pkg19CustomElements03Sync.lean` | a bound prop reads what the props record holds, in every state that a program reaches (`InSync`, `bound_reads_record`), and the property writes and assignments in these states |
| `Pkg19CustomElements03Conserv.lean` | the host is that of `Host.lean` for a runes component without bindable props and `low = lower` (`base_changeAttr`, `base_setProp`, `base_assign`, `base_create`, `base_settle`) |
| `Pkg19CustomElements03Command.lean`, `Pkg19CustomElements03Examples.lean`, `Pkg19CustomElements03Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-03`, satisfiability of the hypotheses and examples, axiom audit |
| `tools/lean-packages/19-custom-elements-03.js`, `tests/suite/90-formal-pkg-19-custom-elements-03/` | the generator and its tests |

- **Props definition** ([[ref:ce.class.observed-attributes]], [[ref:ce.compile.no-inference-unlisted]]). `observed_eq` gives `observedAttributes` for every configuration: the lowercased configured attribute or name of each configured prop in source order, then the lowercased unlisted declared props in declaration order. `unlisted_no_type`: an unlisted prop has no type, whatever its fallback.
- **Attributes** ([[ref:ce.attr.name-default]], [[ref:ce.attr.name-configured]], [[ref:ce.attr.type-string]], [[ref:ce.attr.type-number]], [[ref:ce.attr.type-boolean]], [[ref:ce.attr.type-json]], [[ref:ce.attr.unobserved]], [[ref:ce.attr.change-before]]). `attr_sets_prop` and `attr_updates`: a change of the attribute of a prop (`AttrOf`) stores the converted value, writes it to the props record, and after the flush the DOM and the property show it. `attr_type_*` give the value for each type. `attr_unobserved_change` and `own_name_ignored`: other attributes change nothing. `attr_before_connect`: the value set before the creation is the prop of the instance. When several props claim an attribute, it sets the first record only.
- **Creation** ([[ref:ce.lifecycle.attributes]], [[ref:ce.lifecycle.unknown-attributes]]). `create_stored`, `create_attribute`, `create_unknown` and `create_absent` give the props of a new instance for a stored value, an attribute, an attribute of no prop, and neither.
- **Property writes** ([[ref:ce.prop.set-boolean]], [[ref:ce.prop.set-no-conversion]]). `setProp_passes` covers no instance, an undeclared prop, a bound and a local declared prop; `boolean_prop_passes` and `other_prop_passes` state the two requirements after any program on a new element. An array or a plain object set on an unbound prop with `$bindable()` is read as a state proxy.
- **The props record** ([[ref:ce.prop.record]]). `prop_record`: after any program from the creation of an instance that still exists, an assignment of the component or through the accessor writes the record exactly for a bindable prop that the record had at the creation, and is local otherwise. `assign_bound`: a bound prop then reads the assigned value.

Simplifications: a configured `attribute` that is the empty String is not modelled; attribute changes and creations whose conversion throws end the run; the prop of a new runes instance that is bound, undefined and has a fallback throws `props_invalid_value` ([[ref:sec-initializeprop]] step 4.b), which also ends the run. `Oracle.sameValue` is the equality of the derived of a prop, SafeEquals in legacy mode. A write to the record of a value SafeEquals to the one there stores the new value (they differ for `-0` and `+0` only). The values of the executable carry a mark for state proxies, which the tests compare as object identity. The concrete JSON.parse reads arrays without nested arrays or commas in Strings.

## Targets in another document {#sec-annex-d-elements-pkg-18-06}

`Pkg18SsrHydration06Doc.lean`, `Pkg18SsrHydration06DocEvents.lean`, `Pkg18SsrHydration06DocCommand.lean`.

**Definitions.** `DSt` adds a node document to every node of the array store. `docX mk` is the DOM renderer: a created node *n* gets the document `mk n`, and `insert` adopts the inserted node and its descendants into the node document of the parent. `docRun` runs the program that `runProg` derives from the client model. `dispatch` gives the handlers that run for an event at a node, up to the root.

**Theorems.** `mount_other_document`, `handlers_run`, `dispatch_path`: [[ref:api.mount.other-document]]. `exec_docInv`: along every program each node has the document of its parent. `exec_forget`: the documents do not influence a run.

**Simplifications.** Those of `runProg`: `{@html}` content is not in the program. A target is an element or a fragment, not a Document. A listener that an update adds to or removes from an element that stays (a handler that becomes nullish or no longer is, a spread) is not followed: `handlers_run` speaks about the handlers with which the node was created. `dispatch` ignores `stopPropagation` and the capture phase.

**Command.** `mount-document` mounts a fragment with one state variable into a target in the document *d* and runs updates and clicks.

## Evaluation of client modules, `extend` and the shadow root {#sec-annex-d-elements-pkg-19-01}

The files `SvelteElements/Pkg19CustomElements01*.lean` model a program as a sequence of client modules that share the registry of custom elements ([[ref:sec-custom-element-compilation-client]]), and the elements of the tags that it defines. A module (`Mod`) has the `hmr` and `customElement` options, the `customElement` attribute, the items of its module script and of its instance script. `evalMod` runs the script and then DefineComponentElement ([[ref:sec-definecomponentelement]]); a module that throws does not stop the program (each module is loaded by a dynamic import). Classes are records in the order of their creation, with the class they extend. JavaScript is the oracle `ModOracle`: it evaluates expressions with the name resolution that the model gives, calls `extend`, and can create classes.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements01.lean` | `ModOracle`, `Mod`, `scopeOf`, `evalMod`, `defineCE`, `createClass`, `define`, `run`, and the class of an element (`World.host`) |
| `Pkg19CustomElements01El.lean` | the construction of an element (`callAttach`, `construct`, `createElement`), its child nodes and operations (`eStep`, `eRun`) on top of `hstep` of `ExtCompose.lean`, and its members (`El.member`, by `lookup` of `ExtExtend.lean`) |
| `Pkg19CustomElements01Proofs.lean` | theorems on a module of a program (`At`) |
| `Pkg19CustomElements01Runs.lean` | the scope, registration by user code, whole programs, the relation with `Full/Class.lean` |
| `Pkg19CustomElements01ElProofs.lean` | the shadow root and the members of the class that `extend` returned |
| `Pkg19CustomElements01Js.lean`, `Pkg19CustomElements01Command.lean`, `Pkg19CustomElements01Examples.lean`, `Pkg19CustomElements01Axioms.lean` | a small JavaScript as the concrete oracle, the subcommand `elements-pkg-19-custom-elements-01`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/19-custom-elements-01.js`, `tests/suite/90-formal-pkg-19-custom-elements-01/` | the generator and its tests |

- **Scope** ([[ref:ce.compile.config-scope]]). `scope_own`, `scope_import` and `scope_only` say how a name of `shadow` or `extend` is resolved. `instance_irrelevant`: replacing the statements of an instance script other than its import declarations changes nothing in the run of a program. `config_after_script`: no statement of the module runs after its configuration is evaluated, whatever throws. `config_prefix`: its events after the script are a prefix of the evaluation of `shadow`, that of `extend` and the call of `extend`, empty when the script throws and complete as soon as the component has an `element`.
- **The class** ([[ref:ce.compile.element]], [[ref:ce.compile.no-element]], [[ref:ce.class.extend]]). `element_class` gives, for every module of every program that defines a class, the class C, the value of `shadow`, and `component.element` as C or as what the only call of `extend` returned for it. `extend_calls`: `extend` is called at most once whatever throws, and exactly once also when the tag turns out to be defined, and only when its value is truthy (`extend_truthy`, `extend_falsy`). `no_element` covers the other components.
- **The registry** ([[ref:ce.compile.define]], [[ref:ce.compile.define-twice]], [[ref:ce.compile.define-hmr]], [[ref:ce.compile.no-define]]). `define_tag`, `define_twice_throws`, `hmr_defined`, `no_tag_registry` and `no_tag_register` hold from every state that a program reaches, and to its end. `run_throws_iff`: in a program whose own code throws nothing (`Calm`), a module throws exactly when `hmr` is false and its tag is defined at the start or by an earlier module, and what it throws is the NotSupportedError. `define_full`: without an exception, the registry and the element are those of `defineComponentElement`.
- **The shadow root** ([[ref:ce.class.shadow-none]], [[ref:ce.class.shadow-init]]). `shadow_none_run` and `shadow_init_run` go from the evaluation of the module to every state that operations on an element reach: which `attachShadow` the constructor calls, once, with the value of the literal, and where the nodes of the instance are. `IsClassC` fixes the class C they speak of: the class that the module created and that `extend` was called with. `returned_target`: an `attachShadow` of user code decides the target by what it returns.
- **Members** ([[ref:ce.class.extend]]). `extend_available`: prototype members, instance fields and static members are found in every state, with or without an instance, as long as the program does not assign the name. `extend_members_run` states this for the elements of the tag of a module and the class that its `extend` returned.

Simplifications. A binding of a module script is a variable with a value: runes are not modelled, so `config-scope` is not tested for a reactive variable, where the reference implementation gives the expressions its internal source instead of the value. A module that imports a module that threw is not modelled (ECMA-262 throws the same exception again); an import of a name that is not exported leaves the name unresolved. Bindings that `var` hoists out of a nested statement are not among the items of a script. An exportable snippet is a declaration in front of the module script. Only the items `defineClass` and `defineElement` of a script register classes: code that the oracle runs does not touch the registry, and it does not change an existing class or its prototype. The names given to `customElements.define` are valid names. When `extend` has a truthy value that is not callable, the oracle decides what the call throws. A prototype member of the class returned by `extend` with the name of a prop is found by `El.member`, but the operations of the host still treat the name as a prop. The nodes of an instance are one unit.

The reduction of shadowInit to its mode and of classes to numbers is a simplification of `Full/Class.lean` only.

## Selection of the renderer, renderer modules and server output {#sec-annex-d-elements-pkg-22-01}

The files `SvelteElements/Pkg22CustomRenderers01*.lean` state [[ref:sec-custom-renderer-selection]] and the server rules of custom renderer components on the models that already exist: `SvelteStatic.checkAll` for the compiler, `SvelteElements.place` for crossings, `SvelteSSR` for the server.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers01Select.lean` | `rendererModuleOf` (ComponentRendererModule on the abstract syntax, with the calls of a function option), and that it is what `checkAll`, `A11y.rendererModule` and `Full.componentRendererModule` use |
| `Pkg22CustomRenderers01Client.lean` | `svelte/renderer` by export conditions, client modules with their import declarations, resolution of specifiers, projects (`Project`), compilation and mount (`compileClient`, `mountComp`); the tree records the renderer that created each element |
| `Pkg22CustomRenderers01ClientProofs.lean` | the theorems on compilation, imports, mounts and `createRenderer` |
| `Pkg22CustomRenderers01Server.lean` | `compileServer` (a custom renderer component compiles to an empty component), the server renderer with the logs of instance scripts and the style sheets (`lRender`, `renderPage`), the program without custom renderer components (`pruneProg`) |
| `Pkg22CustomRenderers01ServerProofs.lean` | the theorems on the server output |
| `Pkg22CustomRenderers01Command.lean`, `Pkg22CustomRenderers01Examples.lean`, `Pkg22CustomRenderers01Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-01` (modes `project`, `server`, `call`), satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-01.js`, `tests/suite/90-formal-pkg-22-custom-renderers-01/` | the generator and its tests |

- **The option** ([[ref:renderer.select.true]], [[ref:renderer.select.string]], [[ref:renderer.select.function]], [[ref:renderer.select.function-invalid]]). `select_true`, `select_string` and `select_function` give the renderer module and the calls of the function for a component without the attribute, and `mount_true`, `mount_string`, `mount_function` and `mount_function_null` what renders its content. `checkAll_true`: the option `true` changes no error and no warning of such a component. `project_true`: a project without the attribute mounts the same tree with the option `true` as without it. `compile_function_invalid_only`: with any other result of the function, a component that compiles with the option `true` fails to compile, with `options_invalid_value` as its only error; `compile_function_invalid`: with other errors in the component, this one is among them.
- **The attribute** ([[ref:renderer.select.attribute]], [[ref:renderer.select.attribute-null]]). `select_attribute`, `checkAll_attribute`, `mount_attribute` and `mount_attribute_null`: the attribute decides, whatever the option is, and a function option is not called.
- **The renderer module** ([[ref:renderer.select.resolution]], [[ref:renderer.select.default-export]]). `renderer_like_import`: the renderer is the value that `import x from` the same String gives in a script of a component at the same path. `resolve_moved`, `resolve_relative_file` and `resolve_bare` describe the resolution. `mount_custom` and `mount_no_default`: the default export renders the component, and no other export does. `mountComp_makers`: each element is created by the renderer that is current for its component.
- **`svelte/renderer`** ([[ref:renderer.module.create-renderer]], [[ref:renderer.server.module-stub]]). `createRenderer_client` and `createRenderer_server`, for all export conditions, values and arguments.
- **The server** ([[ref:renderer.server.renders-nothing]], [[ref:renderer.server.no-script]]). `render_prune`: a page has the logs, the style sheets, the body and the head (without comments) of the program from which the custom renderer components are deleted. `custom_node`: a use of one leaves only the comments of a component. `events_not_custom` and `compile_irrelevant`: no log or style sheet comes from a custom renderer component, and its script, template and styles do not matter, even if they would throw. `lRender_sRender` and `render_prune_ssr` connect the renderer with events to `SvelteSSR`.

Simplifications: `mountComp` renders texts, `{@html}` with a String literal, elements without attributes and components without props; it gives an error for other nodes. The resolution of bare specifiers is a parameter of the project. The evaluation order of modules and import cycles are not modelled. An instance script on the server is the list of the expressions that it logs. `render_prune` assumes that in the render no parent threw while it evaluated the props for a custom renderer component (the event `Ev.threw`); `render_prune_ssr` assumes that no instance script throws. `checkAll_attribute` excludes the empty String as the option, which is implementation-defined. `compile_function_invalid` assumes that the other compile options are valid; which of several errors is reported is implementation-defined. The satisfiability of the hypotheses "no compile errors" and "the options are valid" is checked with `#guard`, by evaluation, since the kernel does not unfold the rules that are defined by well-founded recursion.

## Custom element components from their syntax {#sec-annex-d-elements-pkg-19-02}

The files `SvelteElements/Pkg19CustomElements02*.lean` connect the static semantics of SvelteStatic with the client modules of [[ref:sec-annex-d-elements]]: the custom element configuration, the declared props and the Boolean literal bindings, which the evaluation of a module (`Pkg19CustomElements01.lean`) takes as data, are computed from the abstract syntax of the component and the ECMAScript syntax trees of its scripts.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements02.lean` | `Attr`, `IsNull`, `HasTag`; `ceAttr` and `config` ([[ref:sec-readcustomelementoption]]); `topBinding` and `boolBinding` (step 2.c of PropsDefinition, [[ref:sec-props-definition]]); `declaredProps`, `exportNames`; `modOf`, the client module of a component |
| `Pkg19CustomElements02Clean.lean` | which rules of `check` and `checkAll` cannot report the codes of slots and `options_missing_custom_element` |
| `Pkg19CustomElements02Slots.lean` | slot elements and render tags |
| `Pkg19CustomElements02Option.lean` | the compile option and the attribute |
| `Pkg19CustomElements02Bool.lean` | the inferred type `"Boolean"` and the attribute values |
| `Pkg19CustomElements02Command.lean`, `Pkg19CustomElements02Examples.lean`, `Pkg19CustomElements02Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-02`, satisfiability of the hypotheses and examples, axiom audit |
| `tools/lean-packages/19-custom-elements-02.js`, `tests/suite/90-formal-pkg-19-custom-elements-02/` | the generator and its tests |

- **Option and attribute** ([[ref:ce.compile.option-alone]], [[ref:ce.compile.null]]). `isCustomElement_attr`: with the attribute, a component is a custom element component if and only if the option is true or the value is not `null`, in each of the three definitions that rules use. `option_alone_define`: when the evaluation of its module does not throw, the tag is defined with the class of `component.element`, for every value of the option. `option_alone_warning`: the warning is there if and only if the option is false. `option_alone_same`: with a tag, the option has no effect on what any program with the module does; `null_same`: with `null`, the module does what it does without the attribute. `null_ordinary`: with `customElement={null}` and the option false, the module only evaluates its script.
- **Slots** ([[ref:ce.compile.slot-no-deprecation]], [[ref:ce.compile.slot-and-render-tag]]). `slot_deprecated_iff` and `slot_conflict_iff` say exactly when `check` reports the two codes, for every component; `slot_deprecated_checkAll` and `slot_conflict_checkAll` for the compiler with its options.
- **Boolean inference** ([[ref:ce.compile.boolean-inference]]). `type_inferred`: a listed name without `type` has the type `"Boolean"` if and only if `BoolInitial` holds for the scripts. `fallback_inferred`, `variable_inferred`, `module_inferred` and `not_inferred` give the cases for a declaration at any place among the top-level statements. `configProps_find`: of two properties of `props` with the same key the last one counts, at the place of the first. `inferred_change` and `inferred_connect`: a set attribute gives `true` and a removed one `false`, also for a name that is not a declared prop.

Simplifications: the empty tag (implementation-defined) counts as no tag; of several `var` declarations of a name the last counts; a snippet block that is a binding of the module scope is not in the script of `modOf`; a `props` configuration that lists an export name (implementation-defined) throws nothing; in the executable, the scripts have no effect. JavaScript stays a parameter: the oracles of SvelteStatic, `ModOracle` and `CE.Oracle`, whose laws `DefinedLaws` only `inferred_connect` needs.

## Static semantics, styles and `textarea` of custom renderer components {#sec-annex-d-elements-pkg-22-02}

The files `SvelteElements/Pkg22CustomRenderers02*.lean` state [[ref:sec-custom-renderer-static-semantics]] on `SvelteStatic.Unified.checkUnifiedFull` (the command `check-unified`), and the rules about styles and `textarea` on the mount of [[ref:sec-annex-d-elements-pkg-22-01]] and on the client model of `SvelteRender`.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers02Clean.lean` | which groups of rules cannot report the two codes of custom renderers |
| `Pkg22CustomRenderers02Restrict.lean` | `Occurs` (a node at any depth of a template), `Restricted` (the constructs of [[ref:sec-custom-renderer-early-errors]]) and the theorems on the errors |
| `Pkg22CustomRenderers02Relax.lean` | `asDom` (the component compiled without the option), `relaxed`, `AllowedComponent` and the theorems on what is accepted and not reported |
| `Pkg22CustomRenderers02Css.lean` | `cssOut` (the returned and the injected style sheet), `mountCompL` (the mount with its instances), `stylesAfter` (the style elements that it adds) |
| `Pkg22CustomRenderers02Textarea.lean` | the lowering, the instances and the store of a `textarea` |
| `Pkg22CustomRenderers02Command.lean`, `Pkg22CustomRenderers02Examples.lean`, `Pkg22CustomRenderers02Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-02` (modes `check`, `mount`, `textarea`), satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-02.js`, `tests/suite/90-formal-pkg-22-custom-renderers-02/` | the generator and its tests |

- **Errors** ([[ref:renderer.restrict.bind-element]], [[ref:renderer.restrict.transition]], [[ref:renderer.restrict.animate]], [[ref:renderer.restrict.on-directive]], [[ref:renderer.restrict.special-elements]], [[ref:renderer.restrict.css-injected]], [[ref:renderer.restrict.dom-components]]). `incompatible_iff`: `incompatible_with_custom_renderer` is reported at a span if and only if the renderer module is a String and a restricted construct is there. One theorem for each requirement follows. `css_option_checked`: the accepted values of the `css` option give the same diagnostics.
- **What is accepted** ([[ref:renderer.restrict.allowed]]). `custom_iff`: apart from the two codes that only custom renderers have, a custom renderer component has the diagnostics of the same component without the option, minus the relaxed ones. `accepted` and `rejected_iff` follow: allowed constructs are never the reason of an error.
- **Validations that do not apply** ([[ref:renderer.static.no-a11y]], [[ref:renderer.static.no-placement]], [[ref:renderer.static.no-self-closing-warning]], [[ref:renderer.static.no-attribute-name-warnings]], [[ref:renderer.static.textarea]]). `no_a11y`, `no_placement`, `no_self_closing_warning`, `no_attribute_name_warnings`, `textarea_no_error`.
- **`textarea`** ([[ref:renderer.static.textarea]]). `lower_textarea`, `mount_textarea`, `update_textarea` and `textarea_store`: the content is one text child, next to the attributes, after a mount and after every update. `content` is the content without the line feed that starts it as written ([[ref:markup.whitespace.pre-newline]]); `contentParts_lf` and `contentParts_other` say what it removes. The reference keeps that line feed when an expression tag follows in the same text ([[ref:sec-annex-f-pre-newline-expression]]).
- **Styles** ([[ref:renderer.css.not-injected]]). `css_custom` and `css_returned`: the style sheet is returned whatever `css` and `customElement` are. `instances_not_injected` (with the case `mount_not_injected`) and `custom_element_not_injected`: no style element is added for the component, for any instances, or in a document with custom elements.

Simplifications: the order of several errors is not stated. `Input` fixes the shape of the compile options object (`experimental` with `customRenderer` and `async`, then `filename`, then the rest); the command builds that shape. A component has at most one `<svelte:options>`. A style sheet is identified with its `<style>` element; its text is not modelled here. `mountCompL` renders the template nodes that `mountComp` renders. That a DOM custom element component returns no separate CSS follows the reference implementation (Annex E). `class` and `style` of a `textarea` are not among the attributes of `textarea_store`. The generated tests check the codes of the errors, not their positions, which the test format does not have.

## Runs of a host: properties, attribute changes, reflection, reconnection {#sec-annex-d-elements-pkg-19-04}

The files `SvelteElements/Pkg19CustomElements04*.lean` prove theorems on the host of [[ref:sec-annex-d-elements-pkg-19-03]] over programs. A program (`runQ`) is a list of attribute changes, property writes, assignments of the component, reads, connections, disconnections, `flushSync()` and microtasks; a step can be the first pending microtask alone, so every interleaving with the creation, destruction and flush microtasks is covered.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements04.lean` | programs (`LStep`, `runQ`), the log of the values that a run stores (`Store`, `runL`, `lastStored`), the value that a read must give (`required`), the attribute written for a value (`WrittenAs`), `Reflected` |
| `Pkg19CustomElements04Inst.lean` | an instance under one operation: `InstOk`, `Clean`, and when the reflect effect runs (`due_of_stale`, `not_due`) |
| `Pkg19CustomElements04Inv.lean` | the invariants of programs: `run_inv`, `run_sync`, `run_stored` |
| `Pkg19CustomElements04Reflect.lean` | reflection |
| `Pkg19CustomElements04Props.lean` | reads, creation, undeclared props, attribute changes |
| `Pkg19CustomElements04Life.lean` | the first reflection and reconnection |
| `Pkg19CustomElements04Create.lean` | creations from any host, also with own properties from before an upgrade and with a default slot (`Reach`); an attribute with the same value while other changes are pending |
| `Pkg19CustomElements04Command.lean`, `Pkg19CustomElements04Examples.lean`, `Pkg19CustomElements04Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-04`, satisfiability of the hypotheses and examples, axiom audit |
| `tools/lean-packages/19-custom-elements-04.js`, `tests/suite/90-formal-pkg-19-custom-elements-04/` | the generator and its tests |

- **Reading** ([[ref:ce.prop.get]]). `runL` logs what each operation stores, from the list of the requirement and without reference to [[Data]]. `prop_get`: a declared prop of an instance reads the value of the instance, which the DOM shows when no flush is pending; every other read gives the last value of the log, or undefined. The executable prints `required`, computed from the log.
- **Every element** ([[ref:ce.prop.get]], [[ref:ce.prop.set-before]]). `Reach` contains what any number of steps and of creations in full make of a new or upgraded element; the creations perform steps 7.a and 9 of [[ref:sec-host-connected]]. `reach_get` and `reach_created` state reading and creation for all of them. The slot snippet is an argument of each creation.
- **Creation** ([[ref:ce.prop.set-before]], [[ref:ce.reflect.initial]]). `create_given`, `create_last_stored` and `set_before`: the instance is created with the stored values, whatever is queued and whatever the attributes are. `reflect_initial`: after the creation microtask alone, every reflected declared prop has its attribute, fallback values included.
- **Changes** ([[ref:ce.prop.set-undeclared]], [[ref:ce.attr.change]]). `set_undeclared` and `attr_change` give the DOM before and after the next flush; `step_flushes` lists the steps that are flushes.
- **Reflection** ([[ref:ce.reflect.update]], [[ref:ce.reflect.same-value]], [[ref:ce.reflect.boolean]], [[ref:ce.reflect.json]], [[ref:ce.reflect.plain]]). `effect_writes`: whenever the reflect effect runs (`Runs`), it writes every reflected prop. `changed_prop_reflected`: after any program, a reflected prop whose value is not the one that the DOM shows is written by the next flush. `assign_reflected`, `attr_rewritten`, `setProp_reflected` `same_value_kept` and `same_value_pending` say for each operation whether the next flush runs the effect; the last one while other changes are pending. `reflect_boolean`, `reflect_json` and `reflect_plain` give the attribute for every type and value.
- **Reconnection** ([[ref:ce.lifecycle.reconnect]]). `reconnect`: after a disconnection, connecting the element gives the result that it gives for an element that never had an instance and has the same stored values, attributes and own properties. `assigned_stored`: an assignment of the component is stored by reflection only. `create_from_stored`: any creation depends on the stored values, the attributes and the own properties only.

Hypotheses on the oracles: `EqLaws` (SafeEquals and the equality of the derived are transitive, and SafeEquals does not mix undefined with another value), `MixLaw` (a value equal to another one is equal to the values SafeEquals to that one), `FreshLaws` (a value that ConvertHostValue makes of an attribute is never an object that existed before), `DefinedLaws` and `LowerLaws` of the package before. `Distinct`: reflected props have distinct names and attributes.

Simplifications: an exception (JSON.parse, ToString, JSON.stringify, `props_invalid_value`) ends the run. While an own property from before an upgrade shadows an accessor, reads are not modelled. Accessors for export names and mutations inside a state proxy are not in the programs. The executable has a String in place of the slot snippet. The executable has arrays and no other objects.

**Notes.** The exceptions that [[ref:ce.prop.get]], [[ref:ce.prop.set-before]] and [[ref:ce.reflect.same-value]] make are necessary: the slot snippet that the creation stores under `children` in place of a falsy value (test `slot-children-undeclared`), a prop whose assignments write the props record while the record holds undefined (`bound_fallback_rewritten`, test `same-value-bound-fallback`), and a run of the reflect effect because another reflected prop changed (`effect_writes`, test `same-value-other-change`).

## Nodes and attributes of custom renderer components {#sec-annex-d-elements-pkg-22-03}

The files `SvelteElements/Pkg22CustomRenderers03*.lean` state [[ref:sec-custom-renderer-nodes]], [[ref:sec-custom-renderer-attributes]] and [[ref:renderer.construct.svelte-element]] on a direct evaluation of the abstract syntax of `SvelteCore`. The values are those of any `RCtx`, so attributes keep their type, and names are not normalized.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers03.lean` | `Cfg` (the operations on values, the components, `preserveComments` and the choices of Annex E), `elemItems` (the attribute items of a start tag), `plan` (the parts of a block), `evRoot` (the tree of a component), `updL` and `runUI` (the renderer calls of a mount and its updates), `toProg` (the calls as a program of `SvelteElements/Renderer.lean`) |
| `Pkg22CustomRenderers03Store.lean` | `updL_ref`: the calls are valid on the reference store and leave the new tree |
| `Pkg22CustomRenderers03Calls.lean` | the creations and the attribute calls of an update |
| `Pkg22CustomRenderers03Shows.lean` | `Shows` (the elements and comments that a fragment shows), `ev_shows`, and `ev_sep` (the keys of the nodes are distinct) |
| `Pkg22CustomRenderers03Reqs.lean` | the theorems of the requirements |
| `Pkg22CustomRenderers03Exact.lean` | `RFrag` (the exact content of a fragment in a scope), `ev_exact`, `Level` (the same place of two trees), and the theorems of `svelte:element` for updates |
| `Pkg22CustomRenderers03Command.lean`, `Pkg22CustomRenderers03Examples.lean`, `Pkg22CustomRenderers03Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-03`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-03.js`, `tests/suite/90-formal-pkg-22-custom-renderers-03/` | the generator and its tests |

- **Runs.** `run_ref` and `run_shows`: the calls of a mount and any number of updates are valid, and the parent then has the nodes of a tree that shows the markup in the last scope, after the children it had. `any_renderer`: the same for every renderer that satisfies the contract of [[ref:sec-renderer-objects]].
- **Content.** `RFrag` relates a fragment and a scope to the list of texts, comments and elements that they give, with nesting, order, and the attribute items in the scope of each position. `rfrag_det`: there is at most one such list; `ev_exact`: the evaluation gives it; `run_exact`: after a run the mounted tree is the one of the last scope.
- **Nodes** ([[ref:renderer.tree.elements]], [[ref:renderer.tree.comments]], [[ref:renderer.tree.markers]]). `mount_exact`: apart from markers, a mount creates exactly the nodes of this list; `update_exact`: an update creates a part of them. The markers are comments. `clean_keeps`: white space processing drops no element, block or preserved comment.
- **Attribute items** ([[ref:renderer.attr.name-case]], [[ref:renderer.attr.value-as-is]], [[ref:renderer.attr.text-value]], [[ref:renderer.attr.boolean]], [[ref:renderer.attr.style-static]]). `attr_names`, `attr_value_as_is`, `attr_spread`, `attr_text`, `attr_concat`, `attr_bare`, `attr_style_static`; `attr_auto` for the exception of `autofocus`.
- **Attribute calls** ([[ref:renderer.attr.nullish]], [[ref:renderer.attr.update]]). `set_iff` says exactly when `setAttribute` is called; `nullish_never_set`, `nullish_removed`, `changed_set` and `false_set` follow.
- **`svelte:element`** ([[ref:renderer.construct.svelte-element]]). `dyn_place`: the place of its element does not depend on the scope; `dyn_replaced`, `dyn_kept`, `dyn_gone`: at any depth, a new name gives a new node and removes the old one, the same name keeps the node, and a falsy value removes it; `dyn_fragment` states the three from the values of `this`.

Simplifications:

- Exceptions that a boundary handles, declaration tags, `slot` elements, dynamic components, spreads and directives on components, and render tags whose callee is not an identifier are outside the model: the evaluation gives an error for them.
- Event attributes, actions and attachments give no attribute item; they are not modelled here. The class of scoped styles is not added.
- The spread key `__value` is passed as it is, and every kept node is inserted again at the end of its parent. Both are choices that Annex E leaves open.
- A fragment that consists of one preserved comment gives that comment (Annex E allows an empty one), and a component element that contains only comments passes no `children` (Annex E allows it to pass them).
- `svelte:element` whose value is truthy and not a String gives an error.
- `RFrag` takes the parts that a block shows from `plan`; what a block shows is the subject of the block clauses.

## Instances: accessors, exports, component events {#sec-annex-d-elements-pkg-19-05}

The files `SvelteElements/Pkg19CustomElements05*.lean` extend the host of [[ref:sec-annex-d-elements-pkg-19-04]] with the object that `mount` returns, the effects of the component, its exports, and a document of nodes with listeners.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements05.lean` | a component with effects and exports (`EComp`), the object of an instance as property descriptors (`returned`), the prototype of the class (`proto`), effect runs (`flushE`), reads and writes through the object and the element, programs (`runE`), instances made by `mount` (`mountE`), reachable states (`Reach`) |
| `Pkg19CustomElements05Effects.lean` | the invariant of programs (`EInv`, `reach_inv`) and what a flush does (`flushE_spec`) |
| `Pkg19CustomElements05Fallback.lean` | fallback expressions whose value changes (`changeFallbacks`), the states of programs with such changes (`ReachF`, `reachF_inv`) |
| `Pkg19CustomElements05Reqs.lean` | accessors, their fallbacks, setting a prop of an element |
| `Pkg19CustomElements05Exports.lean` | exports |
| `Pkg19CustomElements05Events.lean` | component events and DOM events in a document (`Doc`, `emit`) |
| `Pkg19CustomElements05Command.lean`, `Pkg19CustomElements05Examples.lean`, `Pkg19CustomElements05Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-05`, satisfiability of the hypotheses and examples, axiom audit |
| `tools/lean-packages/19-custom-elements-05.js`, `tests/suite/90-formal-pkg-19-custom-elements-05/` | the generator and its tests |

- **Accessors** ([[ref:ce.compile.accessors]]). `accessors`: in every reachable state the object has an enumerable accessor for each declared prop, whose getter gives the current value. `accessor_parent`: after a change by the parent the getter reads the new value at once. `mount_get`: for a new instance it is the value passed, or the fallback. `accessors_custom_only`: a runes component that is not a custom element has none.
- **Assignments** ([[ref:ce.compile.accessor-sync]], [[ref:ce.prop.set-sync]]). `accessor_sync` and `set_sync` prove `Synced`: when the assignment returns, the prop has the value, the other props are unchanged, no flush is pending, the DOM shows every prop, and each effect that had not run, or had seen another value of a prop it reads, ran once during the assignment. `accessor_ok`: the assignment on a mounted instance does not throw. `elemSet_accessor`: the element assigns through the object of the instance.
- **Undefined** ([[ref:ce.compile.accessor-fallback]], [[ref:ce.compile.accessor-legacy-undefined]]). `accessor_fallback` gives in runes mode the value that the fallback expression has at the time of the assignment; the states are those of `ReachF`, in which programs also change what the fallback expressions read. The reference violates it ([[ref:sec-annex-f-ce-accessor-fallback]]). `accessor_legacy_undefined` gives undefined in legacy mode.
- **Exports** ([[ref:ce.class.exports]]). `export_current`, `export_kept`, `export_initial` and `export_prop`: the property reads the current value of the export, a variable or a prop. `export_none`: undefined without an instance. `export_getter_only`: there is no setter, and a write changes nothing.
- **Component events** ([[ref:ce.event.dispatcher]], [[ref:ce.event.dispatcher-not-dom]]). `dispatcher_calls`: a listener added before the creation of the first instance, or after the creation, and not removed, is called with the dispatched detail. `dispatcher_no_instance`: without an instance, also while the script of a new one runs, none is called. `dispatcher_once`: the listeners called are exactly those added, once each and in order. `dispatcher_not_dom`: no listener of another node is called. `dom_event_reaches`: a bubbling DOM event does reach the listeners of the ancestors.

Hypotheses on the oracles: `EqLaws` of the package before, and `UndefLaws` (StrictEquals does not mix undefined with another value, and the proxy of undefined is undefined).

Simplifications: the reads of an effect are fixed and effects do not write state, so a flush runs each effect at most once. An accessor is not assigned inside another flush. `mount` and `hydrate` give the same instance. Values equal up to the equality of the derived (`+0` and `-0`) are not told apart. An export with the name of a prop is not covered. A dispatch while the script of the instance runs is the one of a host without an instance. The identity of an object that a fallback expression creates is not modelled. The value that an accessor assigns for undefined is a local assignment ([[ref:sec-writepropreference]]): when the props record has a value, a later change of what the fallback expression reads does not change the prop. Capture and other listener options are in [[ref:sec-annex-d-elements-ext]]. After a local assignment to a prop with a simple fallback, whether the parent's undefined discards it is implementation-defined (Annex E), and the generator avoids it.

## Class, style, spread and custom properties in custom renderers {#sec-annex-d-elements-pkg-22-04}

The files `SvelteElements/Pkg22CustomRenderers04*.lean` extend the evaluation of [[ref:sec-annex-d-elements-pkg-22-03]] to components with different renderers, and state [[ref:renderer.attr.class]], [[ref:renderer.attr.style]], [[ref:renderer.attr.spread]], [[ref:renderer.css.scoping-class]] and [[ref:sec-custom-renderer-custom-properties]].

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers04.lean` | `Own` (the renderer, the namespace and the scoping classes of a component), `classX`, `styleX`, `itemsX` (the attribute items of a start tag), `wrapX` (the wrapper of a component), `evRootX` (the tree of a component, with crossings as nodes), `rcL` (the calls of an update with their renderers), `marksOf` and `scopeOf` (the scoping class from the analysis of `SvelteStyle`) |
| `Pkg22CustomRenderers04Items.lean`, `Pkg22CustomRenderers04Reqs.lean` | the class, the style and the merged object of a start tag |
| `Pkg22CustomRenderers04Tree.lean` | `XFrag` (the exact content of a fragment in a scope), `evX_exact` |
| `Pkg22CustomRenderers04Calls.lean` | the calls with their renderers |
| `Pkg22CustomRenderers04Wrap.lean`, `Pkg22CustomRenderers04Upd.lean` | the origin of every element, the wrapper, and updates |
| `Pkg22CustomRenderers04Command.lean`, `Pkg22CustomRenderers04Examples.lean`, `Pkg22CustomRenderers04Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-04`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-04.js`, `tests/suite/90-formal-pkg-22-custom-renderers-04/` | the generator and its tests |

- **Class.** `class_value`: the attribute is one String with the tokens of ClassTokenSet ([[ref:sec-classtokenset]]) and the scoping class, or absent. `class_as_dom`: the same classes as on an element of the DOM model of [[ref:sec-class-attribute]] with the same start tag. `class_nullish`, `class_removed`: when it is absent.
- **Style.** `style_value`: the attribute is the String of the declarations of StyleDeclarations ([[ref:sec-styledeclarations]]), or absent when there is none. `style_as_dom`: the same inline style as in the DOM model.
- **Spread.** `spread_want`: each key of the merged object gives an attribute with its last value as it is, except the keys that `keyX_iff` lists. `spread_update`: what is set and removed when the merged object changes.
- **Scoping class.** `scoping_class`: the String has the scoping class exactly when PruneStyleSheet marks the element. `elems_from`: every element of a tree, on every side of every crossing, has the class of its own component.
- **Wrapper.** `wrap_component`, `wrap_fragment`: a component element with custom property attributes, static or dynamic, or a `svelte:component`, is in exactly one element, whose content is that of the component that is rendered now (`shown`, `Renders`), or empty when there is none; `wrap_decls`: its declarations; `wrap_name`, `wrap_text`: `svelte-css-wrapper` and `display: contents` outside the SVG namespace; `inside_svg`, `wrap_in_element`: the content of an element is in the SVG namespace only in an SVG element other than `foreignObject`, and the wrapper elsewhere is `svelte-css-wrapper`; `wrap_dom`, `wrap_as_dom`: in DOM content the wrapper is that of a DOM component, with the crossing inside.
- **Calls.** `mount_rc`, `update_rc`, `attr_from`: each node is created, and each attribute set, by the renderer that is current at its place. `element_update`, `wrap_update`: at any depth an update keeps the element, sets the new String when it is another one, and removes the attribute when there is none any more.

Simplifications:

- The simplifications of [[ref:sec-annex-d-elements-pkg-22-03]] apply, except that the scoping class is added here, and that dynamic component elements and `svelte:component` are in the model (`dynOf`, `shown`). `svelte:self` is not.
- A crossing is a node of the tree that stands for the node of the connection in the host and the container in the guest. The calls of `embed`, `host` and the teardown are the subject of [[ref:sec-annex-d-elements-crossings]].
- A crossing has no attributes, and the class, the style and the namespace of a DOM element in the tree are those of the custom renderer rules; only its wrapper is compared with the DOM model.
- The parameters `keepStyle` (whether a `style` value without a directive and without declarations is set), `svgName` and `svgDisplay` (the wrapper in SVG positions) are choices of the implementation.
- The `on` keys of a merged object give no attribute item; their listeners are not modelled here.
- The content of a snippet block and of a boundary is read as that of a component element by the style sheet analysis.

## The environment of a hosted instance {#sec-annex-d-elements-pkg-19-06}

The files `SvelteElements/Pkg19CustomElements06*.lean` put the host of [[ref:sec-annex-d-elements-pkg-19-03]] in its environment: child nodes of the element and of its shadow root, the options of the call of `mount` (steps 10 to 12 of [[ref:sec-host-connected]]), component contexts, effects and teardowns of a tree of components, transitions, slots, and evaluations that throw. A program (`runE`) is a list of operations; one of them is a single pending microtask, so every interleaving with the creation, the destruction and the flush is covered. `Reached` is the set of states that programs reach.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements06.lean` | the host (`EHost`), the props record with the reserved entries, the creation (`createE`), the destruction (`destroyE`), operations (`stepE`) and programs |
| `Pkg19CustomElements06Inv.lean` | the invariant of programs (`Inv`, `inv_reached`) |
| `Pkg19CustomElements06Reqs.lean` | target, contexts, flushes, `$host()`, errors, destruction |
| `Pkg19CustomElements06Props.lean`, `Pkg19CustomElements06Later.lean` | the reserved entries and `children`; `children` over programs |
| `Pkg19CustomElements06Grow.lean`, `Pkg19CustomElements06Motion.lean`, `Pkg19CustomElements06Intro.lean`, `Pkg19CustomElements06New.lean`, `Pkg19CustomElements06Life.lean` | transitions: lemmas on the machine of `SvelteRender/MotionUnits.lean`, and the theorems on the host |
| `Pkg19CustomElements06Css.lean` | pages with style sheets |
| `Pkg19CustomElements06Command.lean`, `Pkg19CustomElements06Examples.lean`, `Pkg19CustomElements06Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-06`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/19-custom-elements-06.js`, `tests/suite/90-formal-pkg-19-custom-elements-06/` | the generator and its tests |

- **Target** ([[ref:ce.lifecycle.target]]). `create_target`: the nodes of the instance are the content of the shadow root, or they follow the child nodes that the element has.
- **Contexts** ([[ref:ce.lifecycle.no-context]]). `reads_from_empty`: every context read of a hosted component, at the creation or in a branch created later, is computed from the empty map and the `setContext` calls of hosted components. `outer_invisible`: a key that none of them sets is not found, whatever contexts surround the element.
- **Flushes** ([[ref:ce.lifecycle.no-flush]]). `create_no_flush`: the creation evaluates the scripts and the template and runs no effect. `runs_need_flush`: no operation that does not flush runs one. `first_flush`: the next flush runs each registered callback once.
- **Reserved entries** ([[ref:ce.lifecycle.reserved]]). `rest_sees`, `identifier_sees`, `dollar_props_sees` and `dollar_rest_sees` give the keys and values of the four objects in every state; `created_keys` gives the props of a new instance.
- **Host** ([[ref:ce.lifecycle.host]]). `host_value`: `$host()` is the element whenever there is an instance.
- **Transitions** ([[ref:ce.lifecycle.no-intro]]). `hosted_no_intro`: the creation calls no transition function. `hosted_flush_intros`: in any state with an instance, when a flush makes an `{#if}`, `{#key}`, `{#each}` or `<svelte:element>` at any depth create content (`Creates`), the intros of the content run as for any component (`dueL`), and `created_only` says that the creation of the content requests no other run. `hosted_then_intros` is the case of a program that writes to the state after the creation and flushes.
- **Errors** ([[ref:ce.lifecycle.creation-error]]). `creation_error`: the microtask completes, the exception is reported, there is no instance and no node of one (whether an empty text node remains is implementation-defined; in the model none does). `connect_returns`: connecting an element never throws. `retry`: a later connection evaluates the component again.
- **Destruction** ([[ref:ce.lifecycle.destroy]]). `destroy_removes`: the nodes are removed, then the teardowns and `onDestroy` callbacks of all component instances run, each once. `destroy_after_flush` says which they are after any flush, and `disconnect_destroys` that one microtask after the disconnection suffices when nothing else is pending.
- **The slot snippet** ([[ref:ce.slot.children]]). `Provided` is the condition of the requirement. `children_passed`, `children_kept`, `children_truthy_kept` and `children_not_provided` say when the instance receives it, `children_later` that every later instance does, after any program that writes no `children` value, and `children_stored` that another stored value is passed as it is when the condition does not hold; `children_rendered` says what it renders.
- **Style sheets** ([[ref:ce.compile.css-injected]]). `css_added`, `css_only` and `css_once`: after a flush a root node has the style sheets of the components with an instance whose anchor it is the root node of, each once. `css_option_irrelevant`: the `css` option changes nothing.

Hypotheses: `noNested` (no nested call of `mount` while the template is instantiated; what IntrosEnabled is after one is implementation-defined, [[ref:sec-annex-e-transitions-list]]); for the intros of new content, that no transition function throws. `created_keys` assumes that a slot snippet stored under `children` is that of the default slot, which only a program that stores another one could violate.

Simplifications: the instance script throws at its start and the template at its end. The template of the component is a list of texts, props, slots and `{@render children?.()}`; the tree of components, the elements with transitions and the content are separate parts of the component, whose relative order in the document is not modelled. `first_flush` is about a flush directly after the creation; writes in between are only tested. An instance destroyed before its first flush is not in the model of style sheets. With `shadow: "none"`, the reference keeps the anchor of a failed creation in the element, so that a later creation of a component with a default `slot` element receives a slot snippet; the generated tests do not contain this case.

## Events of custom renderer content {#sec-annex-d-elements-pkg-22-05}

The files `SvelteElements/Pkg22CustomRenderers05*.lean` give the elements of [[ref:sec-annex-d-elements-pkg-22-04]] their event listeners, and state [[ref:sec-custom-renderer-events]] and [[ref:sec-custom-renderer-on]].

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers05.lean` | `evsX` (what a start tag says about listeners: event attributes, or the handlers of the merged object, and the actions and attachments), `evRootE` (the tree of a component with this for each element), `elUpd`, `elDel`, `elOff` (the listener calls of an element), `runR` (a run: shown trees and calls of functions that `on` returned) |
| `Pkg22CustomRenderers05Call.lean` | `Prg`, `World`, `callL`: what a call of a listener does, with the reactive context |
| `Pkg22CustomRenderers05Trace.lean`, `Pkg22CustomRenderers05Life.lean` | `Life` (what happened to one element), `run_life`, `Attached` (balanced listener calls) |
| `Pkg22CustomRenderers05Tags.lean` | the names (`target_cases`), start tags, `eval_tags` |
| `Pkg22CustomRenderers05Reqs.lean` | the requirements |
| `Pkg22CustomRenderers05Kept.lean` | `same_kept` (elements stay when only handlers change), calls of listeners have a result |
| `Pkg22CustomRenderers05On.lean` | `Code`, `runO`: `on` anywhere in a program, with the current renderer as state |
| `Pkg22CustomRenderers05Command.lean`, `Pkg22CustomRenderers05Examples.lean`, `Pkg22CustomRenderers05Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-05`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-05.js`, `tests/suite/90-formal-pkg-22-custom-renderers-05/` | the generator and its tests |

- **Event attributes.** `listener_once`: without a spread attribute, exactly one `addEventListener` for each event attribute in the whole life of the element, on the renderer of its content. `target_cases`: the type and the capture option. `listener_current`: the listener calls the handler of the trees shown now. `handler_update`: an update makes no listener call. `same_kept`: the elements themselves are kept when the new trees differ only in handlers, values and texts.
- **Spread.** `spread_attached`: the calls are balanced, and the attached listeners are those of the properties with a handler. `spread_update`: what an update keeps, removes and adds.
- **Destruction.** `destroy_no_remove`, `destroyed_for_good`: no call for event attributes when an element is destroyed or later. `remove_only_nullish`: when a listener is removed.
- **The on function.** `on_run`, `on_off`, `on_called` for actions and attachments. `on_anywhere`, `exec_at`, `turn_at`, `off_anywhere`, `on_anywhere_called` for scripts, effects and content of other renderers inside; `runOps_code` relates the two.
- **Calls.** `event_called`: a listener calls the current handler with the same this value and arguments. `listener_context`: without a reactive context, whatever the caller is.

Simplifications:

- That a template that is evaluated again with other handlers gives trees of the same shape (the hypothesis of `same_kept`) is checked on an example and by the tests, not proved.
- In `runO` code does not throw, and effects have no teardown (those of actions and attachments are in `runR`).
- The simplifications of [[ref:sec-annex-d-elements-pkg-22-04]] apply. Listeners of DOM elements are not modelled.
- An action or attachment is a list of calls of `on` and of the returned functions, and its teardown a list of the latter. An action runs once; an attachment runs again only when its function changes, not when a signal that it reads changes. Attachments that come from a spread object are not in the model.
- The listener calls of an element are placed at its creation, update or destruction. The order between elements, and between event attributes and `on`, is not claimed; the tests do not compare it.
- Omitted `on` options are undefined in the model. The `passive` option of an event attribute (Annex E) is not modelled.
- No theorem relates the node calls of `runR` to those of `updL` of package 03; the tests compare the resulting trees.

## The profiles of an implementation {#sec-annex-d-elements-profiles}

`SvelteElements/Pkg00Front07*.lean` state the requirements of [[ref:sec-conformance-profiles]] for the profiles legacy, custom-elements, experimental-async and custom-renderers. They are about the compiler as a whole, so that the package combines the models of the static semantics and of Annex B.

**Definitions.** `compile` maps a component, with its syntax trees and compile options, to its mode, its diagnostics (`checkAsync`, every early error and warning of the static semantics) and whether it is accepted. `Accepted` and `RejectedWith` are the two outcomes of the requirements. `ValidValue` is the set of the valid values of the attribute `customElement`, stated without the algorithm of [[ref:sec-readcustomelementoption]]. `LegacyMode` is the case in which [[ref:sec-determinecomponentmode]] returns ~legacy~, stated on the syntax trees. `lower` translates a component of a flat fragment to the legacy components of `SvelteLegacy.Pkg91AnnexBLegacy04`, and `program` is what the accepted component does at run time: the machine of Annex B in legacy mode, and the same machine with every declaration a plain variable in runes mode. `js` and `jsRun` are the meaning of the expressions and handlers in ECMAScript.

The command `pkg-00-front-07` runs `compile` and, for a component of the fragment, `program` for a list of clicks.

**Theorems.**

- `async_gated`, `async_gated_module`: [[ref:conformance.profile.experimental-async.gated]]. `async_accepts`, `async_accepted_iff`: [[ref:conformance.profile.experimental-async]]; the option removes the errors `experimental_async` and no other error.
- `renderer_gated`: [[ref:conformance.profile.custom-renderers.gated]]. `renderer_attribute_accepted`, `renderer_accepted_iff`: [[ref:conformance.profile.custom-renderers]].
- `readCustomElement_iff`: the compiler accepts exactly the values in `ValidValue`. `custom_elements_gated`: [[ref:conformance.profile.custom-elements.gated]]. `custom_elements_enabled`: [[ref:conformance.profile.custom-elements]]. Both reduce the acceptance of the component to that of the component without the attribute. `enable_accepts` and `custom_element_accepts`: the option adds no error, so that a component that is accepted without the attribute and without the option is accepted with every valid value, with and without the option.
- `legacy_mode`, `legacy_mode_iff`, `legacy_profile`, `legacy_statements`: [[ref:conformance.profile.legacy]], which states only when the mode is selected ([[ref:sec-annex-d-elements-legacy-profile]] has it for every source text), and semantics of Annex B, which the requirement does not state. In legacy mode the DOM shows the current values of the bindings in every reachable state, and a click gives the bindings the values of the handler in ECMAScript. The target of a statement `$: x = e` has the value of `e` after `mount` and after every event that invalidated a binding that `e` reads, and otherwise keeps the value that the event gave it. `runes_profile`: in runes mode the DOM of the same component never changes.

**Simplifications.** Acceptance is relative: the theorems say that the option and the attribute add or remove exactly the errors named, not that a component has no other error. The theorems about legacy mode have the acceptance of the component as a hypothesis, and `legacy_statements` also that OrderReactiveStatements succeeds, that no two statements assign the same binding and that none reads the binding that it assigns. How the compile options are read is a hypothesis for the option `customElement` (`h0` and `h1`, evaluated on examples), because the equality of option values does not reduce in the kernel. The fragment of `lower` has declarations with literal values, `export let`, reactive statements `$: x = e`, expressions with numbers, strings, identifiers and `+`, assignments `=` and `+=` in click handlers, `p`, `div`, `span` and `button` elements and expression tags; there is no program for other components. Numbers are integers without a bound. The syntax trees do not record the operator of a binary expression, and `lower` reads it from the source text.

## SetCustomElementData over sequences of values {#sec-annex-d-elements-pkg-19-07}

The files `SvelteElements/Pkg19CustomElements07*.lean` run SetCustomElementData ([[ref:sec-setcustomelementdata]], `setCEData` of `Full/Data.lean`) on a page. A program (`step`) creates elements from start tags, defines classes, gives signals new values, flushes, and changes nodes and handlers. An element has own properties, a prototype chain and an upgrade; each attribute has the `render` effect of [[ref:sec-custom-element-data-client]] with its dependencies; expressions and setters are code (`Prog`) that reads signals, asks `$effect.tracking()` and logs. `Reach` is the set of states that programs reach.

| File | Contents |
| --- | --- |
| `Pkg19CustomElements07.lean` | elements, classes, SetterNames, the property assignment, the effects, programs, the calls of a trace |
| `Pkg19CustomElements07Inv.lean` | the invariant of programs (`Inv`, `inv_reach`) |
| `Pkg19CustomElements07Reqs.lean` | the requirements but the spread |
| `Pkg19CustomElements07Land.lean` | where the values arrive: the setter that runs, the own property, static attributes |
| `Pkg19CustomElements07Is.lean` | an `is` attribute whose value is an expression |
| `Pkg19CustomElements07Spread.lean` | sequences of applications of ApplySpreadAttributes (`SvelteRender/UnifySpread.lean`) to a custom element |
| `Pkg19CustomElements07Command.lean`, `Pkg19CustomElements07Examples.lean`, `Pkg19CustomElements07Axioms.lean` | the subcommand `elements-pkg-19-custom-elements-07`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/19-custom-elements-07.js`, `tests/suite/90-formal-pkg-19-custom-elements-07/` | the generator and its tests |

- **What calls leave**. `applied`: in every state, the values assigned to a property are those of the calls that assign it, in order, and the content attribute is that of the last other call.
- **Setters** ([[ref:ce.data.setter]]). `defined_setter`, `setter_receives`: every value reaches the setter unchanged. `mem_setterNames` characterizes SetterNames.
- **Arrival** ([[ref:ce.data.setter]], [[ref:ce.data.undefined-object]], [[ref:ce.data.case]]). `mount_lands`, `flush_lands`: at a creation and at a flush, whatever else runs, the setter named exactly like the attribute is called once with the value, or the own property of that name becomes the value.
- **Attributes** ([[ref:ce.data.defined-no-setter]], [[ref:ce.data.undefined-object]], [[ref:ce.data.undefined-primitive]]). `defined_no_setter`, `undefined_object`, `object_own`, `undefined_primitive`, `text_values`, and `static_text` (an attribute without a value gives `"true"`).
- **Names** ([[ref:ce.data.case]]). `written_names`: everything happens under a name of the start tag, with its case.
- **Updates** ([[ref:ce.data.update]]). `mount_calls`, `flush_calls`, `flush_current`, `only_runs_call`: one call at the creation, and one at a flush exactly when the value changed.
- **`is`** ([[ref:ce.data.is-attribute]]). `is_calls`, `is_as_name`, `ordinary_not_applied`; `dyn_is`: with an expression, the key of a call is the value that `is` has at that time, or the local name if it has none or the empty String.
- **Tracking** ([[ref:ce.data.untracked]]). `setter_untracked`, `deps_exact`, `setter_reads_ignored`.
- **Event attributes** ([[ref:ce.data.event-attribute]]). `event_not_applied`; `event_handled` gives the conclusions of `attribute_called` ([[ref:event.custom-element]]).
- **Spreads** ([[ref:ce.data.spread]]). `spread_key`: what a key does depends on the values of that key only. `spread_setter`, `spread_no_setter`, `spread_default` (`defaultValue` and `defaultChecked`) and `spread_apply` give the values assigned and the content attribute. Null after undefined for a key that disappears is the choice of the algorithm; it is implementation-defined.

**Simplifications.** Setters do not write state or change the DOM. The value of a derived is given with the values of the state. An element is connected when its class is defined, and the class is applied to it at once. In `step`, `is` is a text; an `is` with an expression is modelled for one element, as the sequence of its calls (`dstep`), without its effects. The TypeError of an assignment to an accessor without a setter is recorded and not propagated. The theorems on content attributes need that no other attribute of the element has the same name in another case, because the DOM lowercases names. The cache of SetterNames is not modelled. The elements are in the HTML namespace. The generated tests avoid the defects of the reference and the implementation-defined cases that the generator lists.

## Crossings between renderers {#sec-annex-d-elements-pkg-22-06}

The files `SvelteElements/Pkg22CustomRenderers06*.lean` state [[ref:sec-crossrenderers]] and the snippets of custom renderers with a small language of components (elements, components with props and children, snippets, render tags, if, each and key blocks, boundaries with `failed` and `onerror`, throwing components). Each renderer has its own store of nodes.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers06.lean` | the language, `cross` (CrossRenderers), `run` (rendering a content before an anchor), `mount`, `show_` (an if block becomes true), `handle` (boundaries around an update) |
| `Pkg22CustomRenderers06Sem.lean` | `Sem`: big-step rules for what a content renders, as a tree of instances with how each was rendered; `showL`: that a list of nodes shows this tree |
| `Pkg22CustomRenderers06Store.lean`, `Pkg22CustomRenderers06Run.lean` | `run_ok`: a run follows the rules, its nodes are before the anchor, and nothing else changes |
| `Pkg22CustomRenderers06Facts.lean` | `sem_places`, `sem_owner`, `sem_thrown`, `callsL_places`: facts about every instance |
| `Pkg22CustomRenderers06Reqs.lean` | the requirements, `mount_ok`, `show_ok` |
| `Pkg22CustomRenderers06Command.lean`, `Pkg22CustomRenderers06Examples.lean`, `Pkg22CustomRenderers06Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-06`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-06.js`, `tests/suite/90-formal-pkg-22-custom-renderers-06/` | the generator and its tests |

- **When and how.** `cross_when`: in place if and only if the renderer is the current one. `cross_embed`, `cross_host`: the method, this value and arguments. `calls_of_instances`: one call for each instance that crosses, and no other.
- **Errors.** `cross_error`, `connection_error`: when a crossing throws, and that nothing is inserted. `boundary_cases`, `mount_ok`, `show_ok`: where the exception goes.
- **Nodes.** `cross_parent`, `cross_parent_element`, `cross_no_node`, `custom_in_custom`, `component_in_place`.
- **Snippets.** `sem_owner`: the renderer of the declaring component. `snippet_as_component`: a snippet crosses as a component does. `render_mismatch`, `raw_invalid`, `raw_failed`, `raw_failed_update`: the two errors.

Simplifications:

- A boundary handles an exception at once: it calls `onerror` and renders the `failed` snippet where the exception was thrown, and not in a boundary task as [[ref:svelte-boundary.timing]] requires, when the content after the boundary has been rendered. This changes the order of the calls, which the tests with such a boundary do not compare. When an outer boundary handles another exception afterwards, the reference does not run the task of the inner one ([[ref:svelte-boundary.destroyed-before-handled]]), but the model has already; the random programs in which two boundaries handle an exception in one step therefore compare only the exception and the tree. When nothing handles an exception of a `failed` snippet, it also changes what else has been rendered and, when that throws too, which exception comes first: `mount_ok` then speaks of an exception of `mount`, while `mount` has already returned then. Random programs with a step that ends in an exception after a boundary handled one are left out.
- An `onerror` function only records its call. It does not throw and does not call the reset function, and the arguments of the `failed` snippet are omitted.
- The result of a render tag without optional chaining for a nullish value is one `TypeError`; [[ref:render.nullish]] leaves it to the implementation outside development mode, and no test uses it.
- Snippets have no parameters and see the names around their fragment, not their siblings. A function that is no snippet renders nothing. The HTML of a raw snippet is one element with a text. Attributes are omitted.
- Connections have a new node and a new container. Shared containers, teardown and `destroy`, delegated events, context and the reactivity of props are not modelled. The content of a crossing that is removed stays in its container.
- An each block has k items and does not change. The only update is an if block that becomes true.
- Whether content is in the tree or in a fragment when a crossing is made is a parameter (`Prog.buf`).
- `show_` and `handle` check that the markers they use are in the tree, and `run` has fuel; otherwise they end with a `model` error, which the theorems exclude and the command reports.

## Life of content across renderers {#sec-annex-d-elements-pkg-22-07}

The files `SvelteElements/Pkg22CustomRenderers07*.lean` state how content that belongs to several renderers is mounted before an anchor, updated, moved, and destroyed, and what boundaries do with its exceptions. A template has texts, texts with an `await` expression, elements, components and snippets with a renderer, if blocks, keyed each blocks and boundaries with `onerror`, `failed` and `pending`. Its expressions are functions of a scope of any type. Each renderer has its own store of nodes, and an operation of a renderer reads and changes only this store.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers07.lean` | templates `Tm`, instances `Inst`, `mk` (rendering before an anchor), `upd` (an update), `kill` (destroying), `mount` |
| `Pkg22CustomRenderers07Step.lean` | `Good`: the stores hold an instance; `Gone`: what holds when `destroy` is called; `Step`: a change of one region of a parent that accounts for every node and every crossing |
| `Pkg22CustomRenderers07Ops.lean`, `Pkg22CustomRenderers07Run.lean`, `Pkg22CustomRenderers07Update.lean` | `kill_step`, `mk_step`, `upd_step`: destroying, rendering and updating are such steps, also when they throw |
| `Pkg22CustomRenderers07Shows.lean` | `Of`: an instance is the content of a template in a scope; `mk_of`, `upd_of` |
| `Pkg22CustomRenderers07Pure.lean`, `Pkg22CustomRenderers07InPlace.lean` | rendering and updating without stores and renderers; `life_in_place` |
| `Pkg22CustomRenderers07Uses.lean` | a renderer to which no part of the content belongs is not used |
| `Pkg22CustomRenderers07Reqs.lean` | the requirements |
| `Pkg22CustomRenderers07Deep.lean` | `Kept`: the crossings that an update has no reason to end; `Part`: a part of the content at any depth, with its template, scope, renderer and parent; exceptions of `pending` snippets |
| `Pkg22CustomRenderers07Command.lean`, `Pkg22CustomRenderers07Examples.lean`, `Pkg22CustomRenderers07Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-07`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-07.js`, `tests/suite/90-formal-pkg-22-custom-renderers-07/` | the generator and its tests |

The theorems hold for every template, sequence of updates and answer of `embed` and `host`, and unless they say otherwise also when an exception is thrown.

- **Anchor.** `mount_anchor` ([[ref:renderer.mount.anchor]]): the content is between the children before the anchor and the anchor, no other node changes, and an unmount gives the target of before.
- **Container and node.** `container_content`, `container_appended` ([[ref:renderer.cross.container]]); `node_inserted`, `node_moved`, `item_moved`, `cross_stays`, `kill_ends` ([[ref:renderer.cross.node]]).
- **Teardown.** `root_ends`, `update_ends` ([[ref:renderer.cross.teardown]]): every crossing ends exactly once, and `Gone` holds in the stores at the time of the call of `destroy`.
- **Updates.** `updates_reactive`, `cross_reactive`, `cross_stays`, `upd_unused` ([[ref:renderer.cross.reactivity]]).
- **Boundaries.** `boundary_mount`, `boundary_update`, `pending_mount`, `pending_update`, `life_in_place` ([[ref:renderer.cross.boundary]]); `boundary_states`, `boundaries_drawn`, `boundary_new`, `boundary_settles` ([[ref:renderer.construct.boundary]]).

Simplifications:

- A crossing inside the content of another one ends while its node is still in the container of the outer crossing, whose own node is already removed. This is the order of the reference implementation, and the case "by removing host content that contains it" of [[ref:renderer.cross.teardown]]; `Off` therefore follows the way up through the containers.
- A boundary handles an exception at once, and not later in the flush ([[ref:svelte-boundary.timing]]). The order of crossings that are made, and of `destroy` calls, can differ then; the tests do not compare the order of `destroy` calls in steps where a boundary handles an exception and in random programs.
- When new content throws while an update renders it (a branch, an item, a `failed` snippet) and no boundary handles the exception, the part that was rendered stays in the model until the unmount; the reference implementation destroys it at once. The tests do not compare this case.
- An update evaluates all expressions of the content again, in template order, where an implementation evaluates those whose dependencies changed. Expressions have no side effects.
- A renderer returns a new container for each crossing, which can have nodes already. That a container is used by several crossings at the same time is covered only by `container_appended`, for rendering, and not by updates and teardown.
- `pending` is shown when the content waits at its first rendering. Content that waits again in a later update stays visible. `life_in_place` assumes that the renderers connect.
- Components are inlined, so that a template is not recursive. Attributes, `{#key}` blocks, `{:else}` of each blocks, effects, transitions, and an `onerror` function that throws or resets the boundary are left out.

## Shared containers, hydration and renderer objects {#sec-annex-d-elements-pkg-22-08}

The files `SvelteElements/Pkg22CustomRenderers08*.lean` state how the contents of crossings that share a container are ordered, how DOM content with custom renderer components is hydrated, and which properties of a renderer object the implementation reads.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers08.lean` | `syncBox` (SyncSharedContainer), `settle` (its repetition), templates, `mk`, `upd`, `kill`, `mount`, `Mounted.steps` |
| `Pkg22CustomRenderers08Order.lean`, `Pkg22CustomRenderers08Tree.lean`, `Pkg22CustomRenderers08Sync.lean`, `Pkg22CustomRenderers08Ops.lean`, `Pkg22CustomRenderers08Run.lean`, `Pkg22CustomRenderers08Zone.lean` | the order of a group, tree order, the invariant of the containers, that rendering, updating and destroying keep it, and that content is between the markers of its crossing |
| `Pkg22CustomRenderers08Shared.lean`, `Pkg22CustomRenderers08Cycle.lean` | the requirements; a program whose repetition does not end |
| `Pkg22CustomRenderers08Hydrate.lean` | `strip` (server content), `hyd` (hydration), `hydrate_custom` |
| `Pkg22CustomRenderers08Object.lean`, `Pkg22CustomRenderers08Usable.lean` | renderer objects, `execO`, `usable`, `usable_shows` |
| `Pkg22CustomRenderers08Command.lean`, `Pkg22CustomRenderers08Examples.lean`, `Pkg22CustomRenderers08Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-08`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-08.js`, `tests/suite/90-formal-pkg-22-custom-renderers-08/` | the generator and its tests |

- **Order.** `shared_container` ([[ref:renderer.cross.shared-container]], [[ref:renderer.cross.shared-container-nested]]): for every template, answers of the renderers and sequence of updates and microtasks, the contents of every shared container are in the order of their host nodes whenever a user effect of an update, or code after a microtask, sees them. `shared_container_order` states it for the content of all rendered crossings, which is between their markers.
- **End of the repetition.** `shared_container_step_ends`: it ends when no shared container of the updated tree is nested in itself. `shared_container_ends`: every run ends when the containers have an order for all answers. `cycle_never_ends`: with two containers that are nested in each other, a program exists in which every round moves content.
- **Hydration.** `hydrate_custom`, `hydrate_opens` ([[ref:renderer.server.hydrate]]).
- **Objects.** `reads_listed`, `unlisted_irrelevant`, `object_run`, `content_no_connect`, `usable`, `usable_shows` ([[ref:renderer.interface.operations]]).

Simplifications:

- In the model of shared containers the nodes of all renderers are in one store with one numbering; which renderer performs an operation is the subject of [[ref:sec-annex-d-elements-pkg-22-07]]. There are no exceptions, boundaries or snippets. An update evaluates all expressions.
- `Ordered` is about all answers that the renderers can give, also to calls that a program does not make; `Acyclic` is about the containers of one tree.
- The DOM part of a hydrated template has no `await` expression, `pending` snippet, attributes or merged texts, and the content of its boundaries does not throw when it is rendered first; a mismatch is an exception, without the recovery.
- That a program of `XProg` is what the implementation does is the assumption of [[ref:sec-annex-d-elements-rext]]; the tests record the properties that the implementation reads.

SvelteRender (06-render.md):

## The attributes of the options element {#sec-annex-d-elements-options}

`SvelteStatic/Pkg01SourceText09*.lean` and `SvelteElements/Pkg01SourceText09*.lean` state the early errors and the warnings of [[ref:sec-svelte-options-early-errors]] and [[ref:sec-svelte-options-warnings]] on the whole static compile.

**Definitions.** `StaticValue` is [[ref:sec-staticoptionvalue]] as a relation, `ItemError` the error of one item of the start tag, and `optionsRecord` the algorithm of [[ref:sec-svelteoptionsrecord]]. `diagnostics` is the list of the diagnostics of `Pkg00Front07.compile`, with the warning `options_missing_custom_element` computed from the effective compile option (`effectiveOption`); `Reports` says that it contains a code at a position. `optionsError` is the error that ends the compilation because of `<svelte:options>`.

The command `pkg-01-source-text-09` prints `diagnostics` and `optionsError`.

**Theorems.** Each says exactly when a code is reported, for every component and all answers of the JavaScript oracles.

- `attribute_kind_iff`: [[ref:options.element.attribute-kind]]. `unknown_attribute_iff`: [[ref:options.element.unknown-attribute]]. `tag_iff`: [[ref:options.element.tag]].
- `staticValue_exists`, `staticValue_unique`: every attribute value has one StaticOptionValue. `boolean_iff`: [[ref:options.element.boolean]]. `namespace_value_iff`: [[ref:options.element.namespace-value]]. `css_value_iff`: [[ref:options.element.css-value]]. `renderer_value_iff`: [[ref:options.element.custom-renderer-value]].
- `renderer_disabled_iff`, `not_set_iff`: [[ref:options.element.custom-renderer-disabled]].
- `duplicate_iff`: [[ref:options.element.duplicate]]. `placement_iff`, `options_at_top`, `options_nested_source`: [[ref:options.element.placement]]. `content_iff`, `options_content`: [[ref:options.element.content]].
- `check_order`, `itemError_unique`, `first_reported`, `optionsError_order`, `optionsError_some`, `optionsError_none`: [[ref:options.element.check-order]].
- `accessors_iff`: [[ref:options.element.accessors-runes]]. `immutable_iff`: [[ref:options.element.immutable-runes]]. `missing_custom_element_iff`, `missing_custom_element_null`: [[ref:options.element.missing-custom-element]].

**Simplifications.**

- The theorems identify an item or an element by its position. `DistinctItems` and `DistinctSpans` say that different ones have different positions, which holds for a parsed source text; `Pkg01SourceText09Examples.lean` has components that satisfy them.
- The kind of an expression (a literal or not) is an answer of the JavaScript oracle. Parentheses around the literal are ignored (`JsSyntax.bareShape`), as StaticOptionValue says.
- A warning is reported unless the `warningFilter` option or a `svelte-ignore` comment that covers the place drops it; the theorems about the warnings say so.
- `diagnostics` computes `options_missing_custom_element` itself, from the same ReadCustomElementOption as `compile`: `compile` compares compile options with the derived equality test of `OptValue`, a `partial` function about which nothing can be proved. The command fails if the two differ. Every other diagnostic is that of `compile` (`reports_iff`).

## Root instances with renderers {#sec-annex-d-elements-pkg-22-09}

The files `SvelteElements/Pkg22CustomRenderers09*.lean` state what the entry points that create a root instance do with renderers: `mount` with and without the `renderer` option, `createClassComponent`, `new` with `compatibility.componentApi` 4, and custom elements. The machine has the state of the runtime: the node stores of the renderers and the log of the connections (`World` of [[ref:sec-annex-d-elements-pkg-22-07]]), the current renderer, the signals, the `Map` objects, the component contexts, and the console.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers09.lean` | components `Comp`, templates `Tpl`, `mk` (instantiation before an anchor), `upd` and `react` (template effects and user effects), `mountW` (MountWithRenderer), `mount`, `createClass`, `newClass`, `hostCE`, `op` (uses of an instance) |
| `Pkg22CustomRenderers09Store.lean` | the current renderer and component context are restored; the machine does with the stores what `Pkg22CustomRenderers07.mk` and `upd` do (`mk_ref`, `upd_ref`); `Placed`: where the content is |
| `Pkg22CustomRenderers09Pure.lean` | the machine without renderers; `mount_alike`, `ops_alike`: two instances of components that differ only in renderers |
| `Pkg22CustomRenderers09Uses.lean` | which nodes the renderers get; when no connection is made |
| `Pkg22CustomRenderers09Ctx.lean` | `Right`: what `getContext` returned in every component |
| `Pkg22CustomRenderers09Cur.lean` | `Cur`: what is shown is current |
| `Pkg22CustomRenderers09Reqs.lean` | the requirements |
| `Pkg22CustomRenderers09Command.lean`, `Pkg22CustomRenderers09Examples.lean`, `Pkg22CustomRenderers09Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-09`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-09.js`, `tests/suite/90-formal-pkg-22-custom-renderers-09/` | the generator and its tests |

- **Props and exports.** `mount_as_dom`, `mount_reactive`, `set_reactive` ([[ref:renderer.mount.props-exports]]): a mount with any renderer behaves as the DOM mount of the same component with DOM components only, for any uses, and shows the current values after a flush.
- **Position and crossing.** `mount_identity` ([[ref:renderer.mount.identity]]), `mount_dom_target`, `mount_current` ([[ref:renderer.cross.mount-dom-target]]), `mount_dom_component` ([[ref:renderer.cross.mount-dom-component]]), `class_component`, `class_component_once` ([[ref:renderer.mount.class-component]]), `custom_element` ([[ref:renderer.ce.crossing]]); `mount_cannot_cross` and `mount_connection_throws` are the exceptions.
- **`new`.** `class_new`, `class_new_quiet`, `class_new_as_dom`, `class_new_destroy` ([[ref:renderer.mount.class-component-new]]); `class_new_given`, `class_new_target_refused`, `class_new_anchor_refused` ([[ref:renderer.mount.class-component-new-dom-target]]), where the renderers throw for any nodes.
- **Context.** `mount_context`, `mount_context_given`, `context_read` ([[ref:renderer.mount.context]]), `cross_context`, `cross_context_deep` ([[ref:renderer.cross.context]]). A snippet that is rendered is a component with the empty script, which changes nothing in the context (`snippet_context`).

Simplifications:

- Templates have texts, elements, if blocks and components. Each and await blocks, boundaries and transitions are not in them. A snippet reads its parameters only; an expression of the component that contains it has to be an argument. Values are Strings or undefined, expressions are names, Strings and concatenations, and effects only log.
- Exceptions come from scripts, from `embed` and `host`, and from operations that get a node as anchor or parent. Creating, changing and removing nodes does not throw.
- An element is inserted before its content is made. The order of insertions is implementation-defined, and the tests do not compare it. When a mount throws, the marker at the end of the target may stay in the model.
- `newClass` mounts with the renderer of the component, where the reference makes that renderer current and mounts without one. Listeners for delegated events are not in the model, nor are the exceptions of the reference for a target that is no DOM node (Annex E).
- A constructor that is called while another component is created flushes in the model. In the reference implementation effects can be lost then ([[ref:sec-annex-f-inv-detached]]), so the tests use a component without effects there.
- `hostCE` is only the creation of the instance in the microtask. When it runs, and attributes, properties and slots, are in the models of chapter 19.
- The reference implementation fails when `mount` without the `renderer` option, or `createClassComponent`, is called while a custom renderer is current. The model follows the requirement, and the generator leaves the case out.

## The customElement attribute {#sec-annex-d-elements-options-custom-element}

`SvelteElements/Pkg01SourceText10*.lean` states the requirements of [[ref:sec-svelte-options-custom-element]] for the diagnostics of a whole component (`Pkg01SourceText09.diagnostics`, which `svelte-model pkg-01-source-text-09` runs).

**Definitions.**

- `TagNameMatch` is the language of TagNameRegExp, with the ranges of its character class as data (`nameRanges`); `TagError` has the two errors of ValidateCustomElementTagName.
- `Property` is the first property of an object literal with a given identifier key. `TagValue`, `PropsValue` and `ShadowValue` are the accepted values of `tag`, `props` and `shadow`; `ValidConfig` is a valid object literal.
- `ObjectError` and `ValueError` have one constructor for each step of ReadCustomElementOption that throws.
- `Setting` has the hypotheses under which a component can be compared with the same component without the attribute.

**Theorems.**

- `matchesTagName_iff`, `validateTagName_some_iff`, `no_tagError_iff`: the functions of the check decide the regular expression and give the errors of ValidateCustomElementTagName.
- `readCustomElement_error_iff`: ReadCustomElementOption, as the check runs it, throws exactly the errors of `ValueError`; `valueError_unique`: a value has at most one.
- `value_iff`: each of the five codes is reported exactly at a `customElement` attribute of `<svelte:options>` whose value has the error, and by no other rule (`XClean.mem_rules`).
- `invalid_iff`, `tagname_iff`, `reserved_iff`, `props_iff`, `shadow_iff`: when each code is reported; `boolean`, `non_object`, `object_shape`, `text_with_expression`: the single requirements; `rejected`: the component is rejected.
- `valid_object`, `empty_tag`, `null_accepted`, `null_configures_nothing`: the accepted values. The component is accepted exactly when it is without the attribute, and for `null` it has the same errors and its client module has no configuration.

**Simplifications.**

- The values of properties of object literals are nodes of an ECMAScript tree, without the parentheses that enclose them, as the syntax oracle gives them.
- Strings are lists of Unicode scalar values: a string literal with a lone surrogate is not in the model.
- `Setting` contains `BoolEq`, that a Boolean compile option equals itself: the derived equality of `OptValue` is a `partial` function, about which nothing can be proved. It is a closed fact, and the examples evaluate it.

## Component custom properties {#sec-annex-d-style-custom-properties}

`SvelteElements/Pkg17Styling11{,Tree,Upd,Reqs,Command,Examples,Axioms}.lean` (namespace `SvelteElements.Pkg17Styling11`, package 17-styling-11) state the requirements of [[ref:sec-component-custom-properties]] on whole component trees. They use the evaluation and the update algorithm of packages 22-custom-renderers-03 and -04 for components that the DOM renders (`DomProg`); the files are in the library SvelteElements for this reason.

**Definitions.** `evFragN` evaluates a fragment to a tree `NT` that keeps the namespaces and the wrappers with their values. `domT` is its view as the tree that the update algorithm mounts, `srvT` as the nodes that server rendering writes, and `srvHtml` the HTML text. `effect` is the render effect of a wrapper on its inline style, `styleAfter` any number of its runs. `compL` gives the computed value of a custom property for every element of a document, with the declarations of the style sheets as a parameter that depends on the place of the element (`Cascade`), and `varOf` what `var()` stands for. `selfL` replaces `svelte:self` by an element of the component.

**Theorems.** They hold for all components, attributes, values, scopes and depths.

- `dom_ev`: the DOM view of the tree is the tree of package 22-custom-renderers-04.
- `comp_part`: the props of a component have no custom property attribute ([[ref:css.custom-property.not-prop]]).
- `wrapper_fragment`, `wrapper_node`, `no_wrapper`, `self_comp`, `wrapper_name`, `effect_first`: which components have a wrapper, its element, inline style and content, which gets the props of the element ([[ref:css.custom-property.wrapper]]). `wrapper_mounted`: the element that the store has for it after the mount and after every update. `inside_mathml`, `same_ns`, `root_svg`, `elem_inside`: the namespace of a position ([[ref:css.custom-property.svg]], [[ref:css.custom-property.mathml]]).
- `effect_next`, `effect_history`, `wrapper_update`, `update_again`: the inline style and the `style` attribute follow the values, and in every update the wrapper is the same node, with the content of the component that is rendered now ([[ref:css.custom-property.dynamic]], [[ref:css.custom-property.dynamic-component]]).
- `custom_inherit`, `comp_val`, `comp_all`, `custom_unset`: the content of the component has the value that was passed, unless a declaration between replaces it ([[ref:css.custom-property.inherit]]).
- `server_fragment`, `server_wrapper`, `server_style`, `server_tag`, `server_none`, `server_live`: the text of the server output, that no value can end the attribute, and that its declarations are those of the client ([[ref:css.custom-property.server]]).

**Simplifications.** An update is the evaluation in a new scope; which changes schedule it belongs to SvelteReactivity. The server output comes from the same evaluation as the DOM; `await` blocks and `{@html}` are not distinguished. Components have no spread attributes, bindings or `let:` directives. The model sets every value that is not the empty String; the DOM ignores a value that is no valid CSS value. The computed values leave out `!important`, and `custom_inherit` excludes values with `var()` or a CSS-wide keyword. The names of the attributes are taken without characters that HTML escapes.

`svelte-model css-custom-properties` runs these definitions, and `tools/lean-packages/17-styling-11.js` generates the tests `90-formal-pkg-17-styling-11` from it: after every step the tree with its namespaces, inline styles and node identities, the computed values, and once the parsed server output and the names of the props.

## Bindings, actions, legacy components, slots, effects and `await` with renderers {#sec-annex-d-elements-pkg-22-10}

The files `SvelteElements/Pkg22CustomRenderers10*.lean` state that the remaining constructs of [[ref:sec-custom-renderer-constructs]] and slots ([[ref:renderer.snippet.slots]]) work with renderers as in the DOM. A program is the source of a component element (`Src`). The machine has the node stores of the renderers and the log of the connections (`World` of [[ref:sec-annex-d-elements-pkg-22-07]]), the attribute calls, the current renderer, the signals, the instance exports objects, and the console.

| File | Contents |
| --- | --- |
| `Pkg22CustomRenderers10.lean` | scripts (`Stmt`), effects (`Eff`), sources `Src`, `elab'` (puts slot content at the `<slot>` elements, with its renderer), `mk` (instantiation), `upd` (a traversal), `react` (the effects that are due), `tear` (teardowns), `flushL` (a flush), `mount`, `op` |
| `Pkg22CustomRenderers10Store.lean` | the machine does with the stores what `Pkg22CustomRenderers07.mk` and `upd` do (`mk_ref`, `upd_ref`); `Placed`: where the content is |
| `Pkg22CustomRenderers10Pure.lean` | the machine without renderers; `mount_alike`, `ops_alike`: two programs that differ only in renderers |
| `Pkg22CustomRenderers10Cur.lean` | `Shows`: after a flush that ends the content shows the signals |
| `Pkg22CustomRenderers10Elems.lean` | `els`, the elements with their renderers; invariants of actions, attachments and effects; owners of slot content; the last attribute calls |
| `Pkg22CustomRenderers10Reqs.lean` | the requirements |
| `Pkg22CustomRenderers10Async.lean` | `await` expressions: any `Machine` that commits batches with the templates of package 07 (`machine_shows`, `machine_as_dom`), and the batches of `SvelteAsync` as such a machine |
| `Pkg22CustomRenderers10Late.lean` | the machine `Late`: `await` expressions in content that an update creates |
| `Pkg22CustomRenderers10Command.lean`, `Pkg22CustomRenderers10Examples.lean`, `Pkg22CustomRenderers10Axioms.lean` | the subcommand `elements-pkg-22-custom-renderers-10`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/22-custom-renderers-10.js`, `tests/suite/90-formal-pkg-22-custom-renderers-10/` | the generator and its tests |

- **As in the DOM.** `program_as_dom`: a program with any renderers and the same program with DOM components have the same console, signals, exports objects, results and content but for the nodes, after any operations ([[ref:renderer.construct.bind-component]], [[ref:renderer.construct.legacy]], [[ref:renderer.construct.effects]]). `effects_run`: after a flush all effects have run.
- **Bindings.** `bound_prop`, `function_prop` (function bindings), `bound_assign`, `bind_this_effect`, `bind_this_set`, `bind_this_null` ([[ref:renderer.construct.bind-component]]).
- **Actions and attachments.** `use_attach` ([[ref:renderer.construct.use-attach]]): they are called with the node that the renderer of the element created, and with no other.
- **Rendering.** `program_rendered` ([[ref:renderer.construct.legacy]]): the content is at its place in the stores and current, and the last call for every attribute, `slot` too, has its value.
- **Slots.** `slot_content`, `slot_crossing`, `fill_renderer` ([[ref:renderer.snippet.slots]]).
- **`await`.** `async_shows`, `async_settled` (when all promises are settled the content is inserted and current), `async_as_dom`; and `late_shows`, `late_settled`, `late_as_dom` for expressions in content that an update creates ([[ref:renderer.construct.async]]).

Simplifications:

- Templates have texts, elements, if blocks without `{:else}`, components and `<slot>` elements. Values are Strings, `undefined`, `null` and exports objects; expressions are names, Strings, concatenations and a test for truth. Effects, actions and attachments only log; no code of the program throws, and `Linked` excludes crossings that no renderer supports. Exceptions are the subject of [[ref:sec-annex-d-elements-pkg-22-07]] and [[ref:sec-annex-d-elements-pkg-22-09]].
- The setter of a function binding assigns one variable. The binding expression is a variable, not a member of an object. When a legacy statement `$: x = e` assigns a prop with a function binding, the model also takes the signals that the setter reads as dependencies of the statement; in the generated tests a setter reads only its argument.
- The fallback value of a prop is used only when the prop is not given; a given value that is `undefined` stays `undefined`. The fallback for it, and the error of [[ref:bindable.bind-undefined]], are the subject of the packages of [[ref:sec-props-rune]]; the generated tests give no `undefined`.
- The effects of a script are not nested.
- With `await` expressions in content that an update creates (`Late`), batches do not overlap: an update comes only when no batch waits. Overlapping batches are in the model of `SvelteAsync`, where every expression exists from the mount on. `machine_shows` and `machine_as_dom` do not depend on this.
- A prop that is given without `bind:` cannot be assigned in the component. A call of a function that the value does not have gives `undefined`.
- Theorems about a state after a flush have the hypothesis that the bound for its rounds was enough; effects that write signals forever exceed every bound.
- In the model, what a reactive statement assigns is seen by all later effects of the same traversal. In the reference implementation effects that it makes dirty can run in the next round, after other effects. No requirement gives this order, and the generator uses such variables only in texts and attributes. The model has the same order for all renderers, and so has the reference implementation.
- With `await`, the model makes the content when the first batch commits. An implementation may make nodes and connections before, as long as nothing is inserted; the tests compare the calls of `embed` and `host` only once the content is shown, and not their order.
- Slot content of another renderer in named slots and with `let:` directives is not in the generated tests, because the reference implementation does not follow [[ref:renderer.snippet.slots]] there (see its NOTE).

## The options object {#sec-annex-d-elements-compile-options}

`SvelteStatic/Pkg01SourceText11.lean` and `SvelteElements/Pkg01SourceText11*.lean` state the errors, the function options and the warnings of [[ref:sec-compile-options-errors]] and [[ref:sec-compile-options-warnings]], and the combination of [[ref:sec-compile-options-combination]], on a whole compilation with its options object.

**Definitions.** `PVal` is a value of the options object, in which a function is a function on values. `compile` validates the object, resolves the options (`resolve`, [[ref:sec-resolvecomponentoptions]], with a log of the calls of function options), and runs the static checks with the resolved options (`Effective`); `compileModule` does the same for a module. `Fault` is the list of the faults of an options object, `UnknownName`, `BadOption` and `BadRenderer` the lists of the requirements, and `Rejects` says that the compilation reports one error only, with the given code if the object has no other fault.

`compileSource` adds the file name of the calls, which is the option `filename` of the same object, and the warnings `css_unused_selector`, for the selectors that the selector analysis of [[ref:sec-annex-d-style]] reports (an input).

The command `pkg-01-source-text-11` runs `compileSource` and `compileModule` and prints the diagnostics, the calls, the resolved options and the codes of all warnings.

**Theorems.**

- `unrecognised`, `unrecognised_module`: [[ref:options.compile.unrecognised]]. `invalid_value`, `invalid_value_module`: [[ref:options.compile.invalid-value]]. `renderer_value`, `renderer_value_module`: [[ref:options.compile.custom-renderer-value]]. `removed`: [[ref:options.compile.removed]].
- `css_value`: [[ref:options.compile.css-value]]. `css_unused`: [[ref:options.compile.css-unused]]. `css_function`: [[ref:options.compile.css-function]]. `custom_element_function`: [[ref:options.compile.custom-element-function]]. `renderer_function`, `renderer_function_unused`: [[ref:options.compile.custom-renderer-function]].
- `calls_filename`: the argument of every call is `{ filename }` with the option `filename`, or `"(unknown)"`. `rejected_only`: a value or a result that is not accepted gives one error only. `renderer_result`: the result of the renderer function is used.
- `removed_warning`, `removed_option_inert`: [[ref:options.compile.removed-warning]]. `deprecated_warning`: [[ref:options.compile.deprecated-warning]]. `filtered_not_reported`, `warning_filter` and their forms for modules, and `every_warning_filtered` and `source_filter` with the warnings of the style sheet: [[ref:options.compile.warning-filter]].
- `element_wins`, `compile_option_used`: [[ref:options.combine.element-wins]]. `mode_effective`, `legacy_effective` and `render_effective` connect the resolved options with the mode of the static checks and with the models of legacy mode and of rendering; `css_effective` does this for a `css` attribute and the model of the styles.

**Simplifications.**

- A function option is a total function of its argument: it has no side effects and throws nothing.
- The function options are called in the order `css`, `runes`, `customElement`, `experimental.customRenderer`. An invalid result ends the compilation, so that the later functions are not called; `custom_element_function` and `renderer_function` say so. The order is not observable for functions without side effects.
- The option warnings are emitted for each compilation; that an implementation may emit them once per process is not modeled.
- The names of the properties of %Object.prototype%, about which the result is implementation-defined, are accepted and ignored by the model, as by the reference; `UnknownName` leaves them out.
- The older checks compare option values with the derived equality test of `OptValue`, a `partial` function about which nothing can be proved. `compile` therefore gives them the resolved options and computes the diagnostics of the options itself. The command fails if the codes differ from those of the older checks on the original object.

## `$host()` in every instance {#sec-annex-d-elements-pkg-06-props-11}

`Pkg06Props11.lean` (package 06-props-11) evaluates `$host()` ([[ref:sec-host-rune-runtime]]) in all instances of a program that uses components in every way that creates one: custom elements, with the host of [[ref:sec-annex-d-elements-pkg-19-06]] and all its operations; `mount` and `hydrate`; server renders; and child components of any of them, at any depth and in branches created later. `$host()` has one definition (`hostOf`): the host entry of the props record of the instance. Nothing in the model says which instances are hosted.

| File | Contents |
| --- | --- |
| `Pkg06Props11.lean` | props records and the attributes of component elements (`Arg`, `build`), templates with attributes (`HT`), the creation of an application with the recovery of `hydrate` (`makeApp`), server renders (`srv`), units (`U`), programs (`World.step`), the log of the evaluations and the values in the live instances (`U.now`) |
| `Pkg06Props11Paths.lean` | every statement that the machine or a server render logs belongs to an instance of the template (`machine_ok`, `srvLog_ok`) |
| `Pkg06Props11Reqs.lean` | the invariant of programs (`WInv`) and the requirements |
| `Pkg06Props11Command.lean`, `Pkg06Props11Examples.lean`, `Pkg06Props11Axioms.lean` | the subcommand `elements-pkg-06-props-11`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/06-props-11.js`, `tests/suite/90-formal-pkg-06-props-11/` | the generator and its tests |

- **The log** (`log_spec`, `log_complete`). The log has one entry for every statement of a script, effect or teardown that ran, with the value of `$host()` at that moment, and every entry belongs to an instance that exists.
- **Hosted instances** ([[ref:host.value]]). `host_value`: while the element has an instance, any code of the root instance gets the element; every logged statement of its instances got it, also in a creation that threw and in teardowns. `script_host`: the step that creates an instance logs the statements of its script with the element. The class may attach a shadow root or not.
- **Other instances** ([[ref:host.not-custom-element]]). `regular_host`: `$host()` is undefined in every instance of an application and of a server render, also in calls that throw, in a hydration that fails and in the `mount` that follows it; `script_regular`: this holds of the statements of the root script while it runs; `app_record`: the record is the one that `mount` makes of its options. `child_host`: it is undefined in every child instance, also of a hosted parent. The reason is `hides_host`: the rest element of `$props()`, `$$props` and `$$restProps` do not contain the host entry, so that no attribute hands it on (`build_noHost`).

**Simplifications.** The attributes of a component element are constants, props of the enclosing instance and spreads of its props objects; a spread of another object can only add values, like a constant. `hydrate` creates the instances of `mount`; the nodes that it claims are left out, and the program says whether the target has a server output that fits, and after how many statements a mismatch is detected ([[ref:sec-hydrate]]). An exception thrown to the program by an operation on an element ends it, and one thrown during a server render is left out. A custom element in the template of a hosted component is an element of its own, whose operations the program gives. The values that context functions return are not recorded. A server render runs the instance scripts and the `onDestroy` callbacks. A prop that a program itself names `$$host` is a value and not a host entry; such names are reserved for the implementation ([[ref:sec-props-conventions]]). In production the reference throws when `$host()` is the only use of the props in a component ([[ref:sec-annex-f-host]]); the generated components also call `$props()`.

## Options that change the output {#sec-annex-d-elements-pkg-01-12}

The files `SvelteElements/Pkg01SourceText12*.lean` state what the compile options and the attributes of `<svelte:options>` change in what a component renders ([[ref:sec-compile-options-semantics]], [[ref:sec-svelte-options]]).

| File | Contents |
| --- | --- |
| `Pkg01SourceText12.lean` | `skel` (the template of a fragment), the creators `mkHtml` and `mkTree` of its nodes, `render` and `runO` (client), `serverHtml` (server) |
| `Pkg01SourceText12Fragments.lean` | the two values of `fragments` |
| `Pkg01SourceText12Shows.lean`, `Pkg01SourceText12Reqs.lean` | `SFrag`: what a source shows, as a relation without templates; `render_shows` |
| `Pkg01SourceText12Options.lean` | `<svelte:options>`, the namespace URIs, `namespace` |
| `Pkg01SourceText12Server.lean` | `server_shows`; comments and white space |
| `Pkg01SourceText12Parts.lean` | each component with its own options, blocks, and the content of `svelte:head` |
| `Pkg01SourceText12Css.lean` | the option `css`, on the model of [[ref:sec-annex-d-style]] |
| `Pkg01SourceText12Dev.lean`, `Pkg01SourceText12DevCover.lean` | the development-only runtime errors, each with a run in which it occurs |
| `Pkg01SourceText12Command.lean`, `Pkg01SourceText12Examples.lean`, `Pkg01SourceText12Axioms.lean` | the subcommand `elements-pkg-01-source-text-12`, satisfiability of the hypotheses, axiom audit |
| `tools/lean-packages/01-source-text-12.js`, `tests/suite/90-formal-pkg-01-source-text-12/` | the generator and its tests |

- **Fragments.** `fragments_same_run` ([[ref:options.fragments]]): a mount and its updates make the same calls on the same nodes, whether the templates are parsed or created node by node, if the HTML parser gives the templates back. `render_tree` needs no hypothesis. `fragments_any_parser` says this for any HTML parser and also for runs that throw; by `creators_agree` its hypothesis is necessary for each template.
- **Comments and white space.** `render_shows` and `server_shows` say that the nodes on the client and the server output are what the source shows. `comment_shown` and `no_comments` ([[ref:options.preserve-comments]]), `frag_exact` and `text_shown` ([[ref:options.preserve-whitespace]]) say what that is for each value. `src_exact` and `comment_in` say it for one component with its own options, and `head_shows` for the content of `svelte:head`.
- **Namespace.** `root_dyn`, `part_dyn`, `block_ctx`, `comp_ctx`, `block_unaffected`, `known_compile`, `root_undetermined`, `block_undetermined`, `regular_unaffected` ([[ref:options.namespace]]); `uri_accepted`, `namespace_uri`, `namespace_uri_run` ([[ref:options.element.namespace-uri]]).
- **`<svelte:options>`.** `options_no_output` ([[ref:options.element.no-output]]): a component renders the same without the element, given the resolved options.
- **Styles.** `Css.css_injected` ([[ref:options.css.injected]]) and `Css.css_external` ([[ref:options.css.external]]) put the result of the compiler, the client and the server together.
- **Development mode.** `Dev.errors` and `Dev.warnings` ([[ref:options.dev.diagnostics]]): a development-only error or warning occurs exactly in development mode when its condition holds. `Dev.errors_covered`: the errors are all those of Annex C but `invariant_violation`.

Simplifications:

- The evaluator has static and dynamic attributes, texts, comments, HTML tags, blocks, snippets, components, `svelte:element` and boundaries. It fails for directives, spreads, attachments, dynamic `class` and `style`, an `xmlns` attribute of `svelte:element`, `noscript` and a `textarea` with dynamic content; `renderHead` renders the content of `svelte:head`, and the other elements that render outside the tree are left out. A value that the implementation sets as a property of an element is an item with the name of the attribute. The theorems are about runs that do not fail.
- The model of the HTML parser does not cover all elements (for example `p`, tables, `select`, `a` and `button`) and does not adjust attribute names of SVG elements. For templates with them the hypothesis `mkChk` fails, and `fragments_same_run` says nothing; `fragments_any_parser` covers them with the parser of the HTML standard, and the generated tests compare the reference with `mkTree` there.
- Each update evaluates the whole component again, and `updL` keeps the nodes with the same position or key.
- Which white space characters are removed when white space is not preserved is the subject of [[ref:sec-whitespace]]; `SNodes` leaves it open there.
- The operations of `ErrCase` come from the models of other chapters; reading a global variable outside Svelte code (`readGlobal`) is defined here.

## The outcome of the compiler {#sec-annex-d-elements-pkg-00-front-12}

`compile` is the whole early phase for the source text of a component, and `compileModule` for a Svelte module ([[ref:sec-conformance-compiler]]). They run in the subcommand `compile-verdict`; generated tests `90-formal-pkg-00-front-12` (`node tools/lean-packages/00-front-12.js`).

| File | Contents |
| --- | --- |
| `SvelteSyntax/Pkg00Front12.lean` | `syntaxCode`: one classifier of syntax errors for all chapters; `ErrorCondition` |
| `SvelteStatic/Pkg00Front12*.lean` | the conditions of the early errors that had no declarative statement: components, special elements, stores, slots, `bind:`, reactive statements, rune calls, assignments |
| `SvelteStatic/Pkg00Front12Closed.lean` | what a match implies for the end tags and the style sheets |
| `SvelteElements/Pkg00Front12Ext.lean`, `Pkg00Front12Verdict.lean` | `earlyVerdict` and `EarlyErr`: the early errors of a component |
| `SvelteElements/Pkg00Front12Module.lean` | `moduleVerdict` and `ModErr`: those of a Svelte module |
| `SvelteElements/Pkg00Front12Compile.lean` | `compile`, `Required`, and the theorems |
| `SvelteElements/Pkg00Front12Command.lean`, `Pkg00Front12Examples.lean`, the three `Pkg00Front12Axioms.lean` | the subcommand, satisfiability of the hypotheses, axiom audit |

- **Acceptance and rejection.** `compile_accept` ([[ref:conformance.compiler.accept]]), `compile_reject` ([[ref:conformance.compiler.reject]]), `no_extra_syntax` and `unknown_block_rejected` ([[ref:conformance.extensions.no-extra-syntax]]): a component is accepted if and only if the goal symbol matches its source text and no early error applies. `module_accept`, `module_reject`, `module_no_extra_syntax`: the same for modules. `early_severity` and `module_severity`: warnings are no part of the conditions. `codes_covered`, `ext_codes_covered` and `other_codes_covered`: no compile error of the static models is without a condition.
- **Codes.** `compile_code`, `compile_code_only`, `module_code`, `module_code_only` ([[ref:conformance.compiler.error-code]]): the code is that of an error that the clauses require, and the only one where they require one.
- **Syntax errors.** `compile_unmatched`: the outcome for a source text that the grammar does not match is the code of `classify`, changed only by [[ref:notation.syntax-error.ts-retry]]. `code_condition` and `code_only`: this code is that of an error condition of the paths on which Match fails. `markup_code`, `block_code`, `continuation_code` and `style_code` carry over the clauses that are proved for the classifiers of the chapters. `reserved_iff`, `unknownTag_iff`, `runsOn_iff`, `debug_iff` and `brace_iff` state the conditions of the rules that no chapter classifier has. `default_code`: where no clause applies, the code is that of a default, or `expected_token`. `irregular_code`: in an open title element or legacy slot element, the end of the source text gives `block_unclosed`. `defaults_code`: without a clause rule, the code is that of the classifiers of chapters 00 and 09. `carried_code`: a code proved for `syntaxErrorBlk` is that of the compiler; `unknown_block_code` is the example `{#unless x}`.

**Simplifications.** Positions are left out; they are implementation-defined. The ECMAScript and TypeScript parsers are parameters: whether they accept a text, and their syntax trees. The generator takes the answers from the parsers of the reference, for ASCII source texts only; where these reject syntax that TypeScript has, as in the head of `for`-`of` ([[ref:sec-annex-f-ts-for-head]]), the model rejects the component too. The clauses about component elements ([[ref:sec-component-elements-syntax]]) are not carried over from the classifier of their chapter; the theorems of chapter 02 about open elements of every kind give their codes. When the source text ends in a debug tag, the code is that of the missing part ([[ref:sec-grammar-notation-syntax-errors]]).

## All compile warnings {#sec-annex-d-elements-warnings}

`SvelteStatic/Pkg00Front13*.lean` and `SvelteElements/Pkg00Front13*.lean` are about the two requirements of [[ref:sec-conformance-compiler]] that speak about all compile warnings together: [[ref:conformance.compiler.warnings]] and [[ref:conformance.compiler.no-other-warnings]].

**Definitions.** The clause of a warning names a kind of place and a condition. `occ sites pos P` lists the positions of the places for which the condition `P` holds, one for each place; `hits sites pos test` is what the executable computes with a test. `clauses` has one row for each code that is about a component, with the condition of its clause, in the predicates of the packages that prove the single clauses; `a11yOcc` has the accessibility warnings, `missingOcc` [[ref:options.element.missing-custom-element]], `Unused` [[ref:css.unused.warning]] for the selectors that [[ref:sec-prunestylesheet]] does not mark as used, `optionOcc` the warnings of [[ref:sec-compile-options-warnings]], and `clausesM` those of a Svelte module. `Required` is false for an occurrence that a `svelte-ignore` comment suppresses or that a custom renderer exempts, and `Passes` is the `warningFilter` option. `run` compiles a source: it is rejected when the checks of the compiler report an error, and has a list of warnings otherwise. `session` is a compiler instance that compiles sources one after another; its `Policy` says whether it emits each warning about compile options once (`once`), and whether an occurrence that it does not report, because the compilation is rejected or `warningFilter` returns false, counts for this (`counts`), which are implementation-defined ([[ref:sec-compile-options-warnings]]). `template` computes the analyzed template ([[ref:sec-css-analysis-template]]) from the abstract syntax of the component, with the snippets that render sites can refer to, and `usedSelectors` runs the analysis of `Pkg17Styling06` on it, with the clones of `selectedcontent` elements. `required` is the number of warnings that the document requires for a code and a place. The command `pkg-00-front-13` runs `session`.

**Theorems.**

- `session_warnings`: for every sequence of sources, every accepted source of it, every code and every place, the number of reported warnings is `required`. This is [[ref:conformance.compiler.warnings]] and [[ref:conformance.compiler.no-other-warnings]].
- `compWarnings_times`, `modWarnings_times`: the same for the warnings of one source, whatever the checks say about its acceptance.
- `no_other`: a reported warning has an occurrence of its condition, and nothing suppresses it.
- `codes_covered`, `conditions_code`, `occurrencesM_code`: every compile warning of Annex C has a condition, and no other code has one.
- `options_once`: an instance with `once` does not repeat a warning about compile options that it has emitted. `options_reported`: an accepted source has each other required warning about compile options; the only exception is a code that an earlier source used (`Used`). `reported_used`: a reported warning is used under every policy.
- `rejected_component`, `rejected_module`: a source is rejected exactly for an error of the checks.
- `table_eq`, `raw_times`, `rawM_times`, `css_times`, `a11y_times`, `optionHits_times`: each rule computes the occurrences of its condition with their multiplicity.

**Simplifications.**

- The syntax trees and the comments of the JavaScript are an input, and so are the forms of the expressions in attributes ([[ref:sec-possibleattributevalues]]). An attribute expression without a form has unknown values. No theorem relates `template` to a declarative description of the analyzed template: it is a transcription of that clause, which the generated tests `styles`, `styles-template` and `styles-selectedcontent` check. If the trees are not those of one source text (`wellFormed`), the result is `malformed`.
- An unused selector is identified by its start position.
- `session` rejects a source when the checks of the other packages do. Where these differ from the document, `compWarnings_times` still gives the warnings.
- In a Svelte module, `svelte-ignore` comments have the effect that they have in a script.
- Where the document leaves a warning implementation-defined (for example [[ref:state.warn.non-reactive-update-handler]]), the model does not report it.

## The behavior of the exports (package 00-front-18) {#sec-annex-d-elements-pkg-00-front-18}

`SvelteElements/Pkg00Front18*.lean` prove [[ref:conformance.runtime.exports]]: every export of every public module is provided, with the behavior that its clauses specify, in the client and in the server runtime. They continue [[ref:sec-annex-d-stdlib-pkg-runtime-exports]], which computes the binding that an import gives. `SvelteSSR/Pkg00Front18*.lean` have the part that no other package proves: the context functions and `createContext` during server rendering ([[ref:sec-context-server]]). `Main.lean` imports the command, since the files import modules of all libraries.

**Definitions.**

- `Req` is a requirement with its proof: the id, a proposition, and a proof of it. `Pkg00Front18Reqs*.lean` have one for each of the requirements that specify an export; the proposition is the conjunction of the statements of the theorems that prove the requirement on the model of the function. The generator checks that these are the theorems that the requirement map gives for the id. `Pkg00Front18ReqsE.lean` has the requirements of other features that constrain an export by its name, such as [[ref:effect.tracking]] for `untrack`.
- `required` lists, for each runtime, the exports with `typeof` of the value and the ids of the requirements that specify their behavior there. The command `export-requirements` prints it.
- `behaviours` gives the `Req` values to the declarations of the runtime (a module and a local name). Exports with the same declaration share them, such as the functions that do nothing on the server. `Behaves` says that the import of an export gives a binding with the type, and that each required id is that of a `Req` of the binding.
- `srun` runs a program of the server: statements, component instances and `render` calls, nested in any way (`SNode`). Contexts, values and statements are those of the package 15-components-06; the root context of a render has no [[Parent]] and has the entries of the `context` option. The command `server-contexts` runs it.

**Theorems.**

- `exports_behave`: on each side, under every list of conditions that selects it, `Behaves` holds for every export of `required` ([[ref:conformance.runtime.exports]]). `claimed_exports`: the same for the exports of any set of claimed profiles, and of the profiles that they depend on.
- `required_exports`: `required` has exactly the exports of the table and of the other public modules. `unspecified`: the only export without a required behavior is `createClassComponent` on the server, where a call is undefined behavior ([[ref:sec-createclasscomponent]]). `listed_all`: the profiles together own the whole table.
- `same_modules`: the namespace of every public module is the same for all lists of conditions of a runtime.
- `srun_eq`: the server machine is the client machine, up to the [[Parent]] of the root contexts, which no context function observes.
- At every point of every program of the server: `server_reads` ([[ref:context.get]], [[ref:context.get.missing]], [[ref:context.get.nearest]], [[ref:context.has]]), `server_set` ([[ref:context.set]], [[ref:context.set.returns]], [[ref:context.set.own-component]], [[ref:context.set.no-effect-on-ancestors]]), `server_leaves`, `server_all` ([[ref:context.all]]), `server_key` ([[ref:context.key]]), `server_parent` ([[ref:context.parent.render-tree]], [[ref:api.render.context]]), `server_outside` and `server_top` ([[ref:context.outside]]), and for `createContext` `server_create`, `server_create_distinct`, `server_elements`, `server_create_get`, `server_create_set`, `server_create_has` and `server_key_secret`.
- `rendered_parent`, `read_anywhere`, `outside_anywhere`: the same with snippets, deriveds and functions of other modules, on the machine of the package 15-components-07 in both configurations.

**Simplifications.**

- That a model describes the function that a declaration denotes is the reading of `behaviours`, not a theorem: the models are of the algorithms of this document, and the generated tests of the packages compare them with the reference. The generator checks in Node.js that each export has the value of the declaration that the model links it to.
- Which requirements specify an export is the reading of the clauses in `required`. The generator checks that the ids exist and that every requirement of the clauses of the exports belongs to an export, except those that are about constructing a component with `new`, accessors, the static method `render`, and custom elements. A requirement of any other clause that names an export belongs to an export too, or is in a list of the generator with the reason (for example a clause that has `flushSync` only as a cause of a flush). This search does not cover the exports whose names are also common words, such as `get`, `on` and `fade`. [[ref:conformance.runtime.client]] and [[ref:conformance.profile.hydration]], about everything that a mounted or hydrated component does, are not listed for `mount` and `hydrate`.
- Each requirement has the simplifications of the package that proves it.
- In `srun`, `render` renders at the call; the reference does so when the result is first read. Programs have no `await`.

**Generated tests.** `tests/suite/90-formal-pkg-00-front-18` has programs for the server runtime, with nested `render` calls, code outside of components, and random programs.

## Legacy components from the source text {#sec-annex-d-elements-legacy-profile}

`SvelteElements/Pkg00Front20*.lean` extend [[ref:sec-annex-d-elements-profiles]] for [[ref:conformance.profile.legacy]]: the compiler is the one that takes a source text (`Source.compile`), and the components that run have most of the constructs of the state and reactive statement clauses of Annex B.

**Definitions.** `runesOnly` has thirteen codes of errors that only runes mode has: `export let`, reactive statements, `$$props`, `$$restProps`, imports of `beforeUpdate` and `afterUpdate`, imports from `svelte/internal`, assignments to the item of an each block, unquoted attribute values of several chunks, and the five errors for the name of a rune that is not called or does not exist. The errors for the arguments and places of rune calls and for state fields of classes are not in it. `lower` reads the syntax trees of a component as a component of `SvelteLegacy.Pkg91AnnexBLegacy04`: `let`, `const`, `var` and `export let` with literals, object and array literals and expressions; functions with at most one parameter; `writable` stores; the reactive statements `$: x = e`, `$: x += e`, `$: { x = e; }` and `$: console.log(e)`; and a template of expression tags, elements, `svelte:element`, buttons with handlers (assignments, mutations, calls of functions and of `push`, `pop` and `fill`), `select` with `bind:value` and nested each blocks. It answers none for every other component. `program` is the program of an accepted source text: the machine of Annex B on the component in legacy mode, and on the component with plain variables in runes mode. `Legacy s c k` says that `s` is an accepted source text, `c` its component, for which [[ref:sec-determinecomponentmode]] returns ~legacy~, and `k` what `lower` reads.

The command `pkg-00-front-20` runs `Source.compile`, `lower`, `program`, `Cfg.mount` and `Cfg.step` for a list of clicks.

**Theorems.** The requirement states the entry point of the profile: which components are compiled in legacy mode. The requirements of Annex B state the semantics of that mode, so the theorems below on programs, statements and templates go beyond the requirement. For every source text:

- `legacy_selected`: the mode is legacy exactly under the condition of the requirement.
- `early_legacy`, `legacy_not_rejected`: a component in legacy mode is not rejected with a code of `runesOnly`.
- `legacy_space`, `legacy_sequence`: `block_unexpected_character` and `attribute_invalid_sequence_expression` are codes of both modes. In legacy mode the first is reported only for an each block or a render tag, and the second only for an attachment of a component.

For every source text whose component `lower` reads:

- `legacy_program`: the program is the machine of Annex B on the component as it is written, so the theorems of [[ref:sec-annex-b-legacy]] about `Cfg` apply to it.
- `order_exists`: OrderReactiveStatements succeeds, because the compiler accepted the source text. `Pkg00Front07.legacy_statements` has this as a hypothesis.
- `statements_mount`: at mount every reactive statement runs once, after the statements that assign its dependencies, on the final values of its dependencies.
- `statements_step`: an event runs each statement at most once, in the same order and on the final values. It runs every statement of which the handler invalidated a dependency, every statement of which another statement invalidated a dependency that it does not assign itself, and no statement without an invalidated dependency.
- `statement_runs_iff`: so a statement that does not read what it assigns runs exactly when a dependency was invalidated. `marks_fire` and `flush_runs` (`Pkg00Front20Flush.lean`) are the parts for the handler and for the flush.
- `template_mount`, `template_step`, `template_invalidated`: the template shows the values of its expressions after mount; an event evaluates an expression again exactly when a signal that it recorded changed; and every expression that reads an invalidated binding shows its current value.

**Hypotheses.** `Ready` and the condition on class expressions are those of [[ref:sec-annex-d-elements-profiles]]. `UniqueAssigns` (a binding that a statement both reads and assigns, as in `$: n += a`, is assigned by no other statement) is a restriction of the theorems on reactive statements; two statements may assign the same binding otherwise. `Pkg00Front20Examples.lean` shows that the hypotheses can be satisfied. The command evaluates `Ready` on every input, and the generator fails when it is false.

**Tests.** `tools/lean-packages/00-front-20.js` generates `tests/suite/90-formal-pkg-00-front-20`: one component for each construct, constructs of `runesOnly` and of the two shared codes with the option `runes` `false` and `true` (not the import from `svelte/internal`, and only one of the five errors for the names of runes), and the two cases that both modes reject. `run-writers` has two statements that assign the same binding.

**Simplifications.** The parser gives the syntax trees. They do not have the operator of a binary expression and the name of a property, which `lower` reads in the source text. `lower` requires that every name is a binding of the component, and that the graph of the reactive statements that the machine orders is part of the graph that the compiler checks for cycles (`linked`). Slots, `let:`, components with their props, events and bindings, `$$props`, `$$restProps`, `svelte:component`, `svelte:self`, `svelte:fragment`, the lifecycle functions, blocks other than each blocks, directives other than `on:click` and `bind:value`, and `componentApi: 4` are not lowered: [[ref:sec-annex-d-legacy]] and the packages of Annex B have separate models for them, and no theorem connects these models to the compiler.
