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

## Simplifications {#sec-annex-d-elements-simplifications}

- **Renderer events, `embed` and `host`.** `addEventListener` and `removeEventListener` are not part of `Renderer`, and `embed` and `host` are modelled only by the choice of `place`; events of renderer content ([[ref:sec-custom-renderer-events]]) are not modelled.
- **Inserting a fragment** is not a valid call of the model (`okInsert`): the contract is not required for it, so the theorems hold for renderers that implement it in any way, and only for programs that do not make it. The implementation does insert fragments; the renderer of the generated tests implements it as [[ref:sec-renderer-objects]] says.
- **An anchor equal to the node.** `insert(parent, node, node)` with node a child of parent is not a valid call of the model either. The table of [[ref:sec-renderer-objects]] allows it (the anchor is "a child of parent") without saying its result; the DOM's `insertBefore` leaves the node in place, the store would move it to the end.
- **Cycles.** A valid `insert` may insert an ancestor of the parent (only the parent itself is excluded), which the store performs and the DOM rejects; programs of the implementation never do it.
- **Renderer exceptions.** A renderer's methods cannot throw; the exceptions of `embed` and `host` ([[ref:renderer.cross.connection-error]]) are not modelled.
- **Lowercasing.** `lower` is `String.toLower`, which lowercases ASCII letters only, where `observedAttributes` uses String.prototype.toLowerCase; the element's `setAttribute` lowercases ASCII letters, as in an HTML document.
- **Hosts.** Slots ([[ref:sec-custom-element-slots]]), events ([[ref:sec-custom-element-events]]), exports, the shadow root options, `extend`, styles, custom elements in templates ([[ref:sec-custom-element-data]]) and server rendering are not modelled. Elements are created after their class is defined, so the upgrade of step 9 of [[ref:sec-host-connected]] is not modelled. The component's own assignments to its props are not modelled. An exception while an instance is created leaves the host as it was before the creation microtask ([[ref:ce.lifecycle.creation-error]] leaves the values already stored).
- **Microtasks.** The pending microtasks of a host are its own queue; microtasks of other code and the exact number of ticks of `await` are not modelled. The microtask flush is scheduled at most once while one is pending, and `flushSync` drops it.
- **Deriveds of declared props.** A re-evaluation that gives a value StrictEquals to the one the derived held stores the new value (they differ only for `+0` and `-0`, [[ref:reactivity.equality.signed-zero]]; the concrete domain has no `-0`). Likewise, a write to the props record that is SafeEquals to the value there stores the new value in `props`, where the source keeps the old one (they differ for `-0` over `+0`). After a local assignment, the fallback of a simple fallback expression may be replaced by the assigned value (Annex E, [[ref:props.reassign.fallback]]); this is not modelled, and it cannot arise on a host: after the creation, the props record never gets undefined for a declared prop (attribute values convert to null or a value, and a declared prop is set through its accessor).
- **The DOM of the instance.** The template is assumed to read every declared prop and every other prop a host can be given, as the generated components do: the DOM shows the current values of the declared props at each flush, and the other props when one of their sources changed. In the reference implementation a property of the props record that the instance never read has no source yet, so the first write to it is not a change; the model treats it as one.
- **The concrete oracle** has integers only, ToNumber for decimal integer Strings only, and JSON for literals, integers and Strings without escapes; the generator only produces such values. Its values have no identity, so `sameValue` treats every array as a new object, not StrictEquals even to itself; the generator gives hosts no array values.
