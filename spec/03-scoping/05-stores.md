---
id: sec-store-subscriptions
title: Store subscriptions
---

In a component, a reference `$name` whose `name` denotes a store reads the current value of that store. The component subscribes to the store when the value is first needed, and unsubscribes when it is destroyed. This clause defines when `$name` is such a **store subscription**, what it evaluates to, and what assigning to it does. The store implementations of `svelte/store` are defined by [[ref:sec-svelte-store]].

## The store contract {#sec-store-contract}

A **store** is any object *s* for which `s.subscribe` is a function. Store subscriptions use the following protocol:

- `s.subscribe(run)` registers the function *run*. The store is expected to call *run* synchronously with its current value, and again with every new value. `subscribe` returns either an **unsubscriber** (a function), or an object with an `unsubscribe` method (as RxJS observables do).
- A **writable store** also has a `set` method, which takes a new value.

### Subscribe ( store, run ) {#sec-subscribe}

```algorithm
Subscribe(store, run)
1. Let result be ? Untrack(() => Call(store.subscribe, store, « run »)).
2. Let unsubscribe be ? GetV(result, "unsubscribe"). (This throws a TypeError if result is undefined or null.)
3. If ToBoolean(unsubscribe) is true, return a new function that, when called, performs ? Invoke(result, "unsubscribe").
4. Return result.
```

- [[req:store.sub.subscribe-untracked]] `subscribe` MUST be called as by Untrack (step 1 of Subscribe): a derived or effect whose evaluation first subscribes to a store MUST NOT depend on the signals that `subscribe` reads.
- [[req:store.sub.contract-function]] When `subscribe` returns a function that has no `unsubscribe` property whose value is truthy (step 3 of Subscribe), calling the unsubscriber returned by Subscribe MUST call that function.
- [[req:store.sub.contract-object]] When `subscribe` returns an object with an `unsubscribe` method (also when the object is itself a function), calling the unsubscriber returned by Subscribe MUST call that method with the object as the `this` value.
- [[req:store.sub.contract-nullish]] When `subscribe` returns `undefined` or `null`, Subscribe, and therefore the evaluation of the store subscription that called it, MUST throw a `TypeError`.
- [[req:store.sub.async-first-value]] If the store does not call *run* during `subscribe`, the value of the store subscription MUST be `undefined` until *run* is first called.

Whether `subscribe` receives further arguments after *run* is implementation-defined. What a component does after it has caught the `TypeError` of [[ref:store.sub.contract-nullish]] is implementation-defined.

## Static semantics {#sec-store-subscriptions-static}

In this clause, a name is **declared at the top level** of a script if the script declares it in the instance scope or the module scope ([[ref:sec-scope-tree]]). This includes `var` declarations nested in blocks and control-flow statements.

### Classification of `$name` references {#sec-store-subscription-classification}

A **dollar reference** is a reference (in either script or in the template) whose name starts with `$`, is not `$` and does not start with `$$` (those are handled by [[ref:scope.dollar.global-reference]]), and that does not resolve to a binding. Its **store name** is its name without the leading `$`.

ClassifyDollarReferences is performed once per component, after all scopes have been built and before the mode is determined.

### ClassifyDollarReferences ( component ) {#sec-classifydollarreferences}

```algorithm
ClassifyDollarReferences(component)
1. For each distinct name N of the dollar references of component, do
   a. Let refs be the list of dollar references named N.
   b. Let S be the store name of N.
   c. Let D be ResolveBinding(S, the instance scope).
   d. If IsStoreSubscription(N, D, component) is false, then
      i. N is a rune reference (see [[ref:sec-runes]]). Continue with the next name.
   e. For each reference r in refs, if ResolveBinding(S, the scope of r) is a binding that is declared neither in the module scope nor in the instance scope, throw a compile error with code `store_invalid_scoped_subscription`.
   f. If S is not an IdentifierName, throw a compile error with code `global_reference_invalid` ([[ref:store.sub.global]]).
   g. If the runes option is not false, then
      i. If D is unresolved and the first code unit of S is an ASCII lowercase letter (`a` to `z`), throw a compile error with code `global_reference_invalid`.
      ii. Else, if D is not unresolved and N is a rune name, then for each reference r in refs whose parent node is a call expression, emit a warning with code `store_rune_conflict`.
   h. For each reference r in refs that occurs in the module script, unless N is a rune name and r is the callee of a call expression, throw a compile error with code `store_invalid_subscription`.
   i. Declare in the instance scope a binding named N whose declaration form is "store subscription" and whose store is S.
```

### IsStoreSubscription ( N, D, component ) {#sec-isstoresubscription}

```algorithm
IsStoreSubscription(N, D, component)
1. Let S be the store name of N.
2. If the runes option of component is false, return true.
3. If N is not a rune name, return true.
4. If D is unresolved, return false.
5. Let init be the initializer of D: the initializer expression of the variable declarator that declares D (the last one in source order if there are several), or empty if D is not declared by a variable declarator or that declarator has no initializer.
6. If init is a call to a rune (its callee is a rune keypath such as `$state`, `$state.raw`, `$derived.by` or `$props`, whose first identifier does not resolve to a binding), then
   a. If the rune is not `$props`, return false.
   b. If S is `props`, return false.
7. If N is `$derived` and D is declared by an import declaration whose module specifier is `svelte/store`, return false.
8. Return true.
```

- [[req:store.sub.declared-store]] A dollar reference whose store name is declared at the top level of the instance script or the module script, or by an import declaration, and that is not a rune reference by IsStoreSubscription, MUST be treated as a store subscription in the instance script and in the template.
- [[req:store.sub.rune-name-undeclared]] When the runes option is not `false`, a dollar reference whose name is a rune name and whose store name is not declared at the top level is a rune reference, not a store subscription.
- [[req:store.sub.rune-name-declared]] When the runes option is not `false`, a dollar reference whose name is a rune name and whose store name is declared at the top level (other than by a rune call) MUST be treated as a store subscription. In particular, `$state` is a store subscription when `state` is a top-level `const`, `let`, function, class or import binding, or a prop declared by `$props()` destructuring.
- [[req:store.sub.rune-declared-by-rune]] When the runes option is not `false`, a dollar reference whose name is a rune name and whose store name is declared by a rune call other than `$props()` (for example `let state = $state(0)`), or by `$props()` when the store name is `props`, is a rune reference.
- [[req:store.sub.derived-import]] When the runes option is not `false`, `$derived` is a rune reference when `derived` is imported from `svelte/store`, and a store subscription when `derived` is imported from any other module.
- [[req:store.sub.runes-false]] When the runes option is `false`, every dollar reference whose store name is an *IdentifierName* (see [[ref:store.sub.global]]) MUST be treated as a store subscription, even if its name is a rune name, including one whose store name is not declared, which then subscribes to a global reference.
- [[req:store.sub.legacy-reassigned-let]] In legacy mode, when the store name *S* of a store subscription resolves to a binding declared by `let` at the top level of the instance script or of the module script (not a prop, [[ref:sec-legacy-props]]) and that binding is assigned anywhere in the component, the binding MUST be legacy state ([[ref:sec-islegacystate]]), even when the template does not reference it and even when it is declared in the module script. Reassigning it therefore re-evaluates the store subscription at the next flush: the previous store is unsubscribed, the new store is subscribed, and everything that reads `$S` is updated. In runes mode no such promotion happens: reassigning a `let` binding that is not declared with a rune does not update anything that reads `$S`.
- [[req:store.sub.global]] When the runes option is not false and the store name is not declared at the top level, a dollar reference that is not a rune reference ([[ref:store.sub.rune-name-undeclared]]) and whose store name starts with an ASCII lowercase letter is an early error with code `global_reference_invalid`, unless a dollar reference with the same name is an error by [[ref:store.sub.scoped]], which is then the error that is reported (step e precedes step g of ClassifyDollarReferences); any other such dollar reference whose store name is an *IdentifierName* (for example `$Foo` or `$_foo`) MUST be treated as a store subscription to the global reference of the store name. A dollar reference whose store name is not an *IdentifierName* (for example `$1foo`, whose store name `1foo` starts with a digit) cannot denote a store; in either mode, it is an early error with code `global_reference_invalid`.

> NOTE: The reference implementation checks only whether the first character of the store name is an ASCII lowercase letter. It accepts `$1foo` (in either mode) and emits a subscription to `1foo`, which is not valid ECMAScript, so the generated code fails to load; the check has been unchanged since commit fe8a9ce31 (Svelte 4 had the same defect). This is a defect of the reference implementation; the remedy (the error, or a plain global reference) is inferred.

### Static semantics: early errors {#sec-store-subscriptions-early-errors}

- [[req:store.sub.scoped]] It is an early error with code `store_invalid_scoped_subscription` if a store subscription `$name` occurs at a position where `name` resolves to a binding that is declared neither at the top level of the module script nor at the top level of the instance script (for example a variable of a function, a function parameter, an each item, a snippet parameter, a `{@const}`, a declaration tag, or a `{:then}` value).
> NOTE: The scope of a reference in the collection expression of an each block is the scope in which the block occurs ([[ref:scope.each]]), so `{#each $items as items}` subscribes to the top-level `items` and is not an error. The reference implementation looks for the scope of a reference by walking up the AST path, finds the each scope for the collection expression, and rejects the reference with `store_invalid_scoped_subscription`. It accepts the same reference in the `{:else}` branch, and `{#await $v then v}`. This is a defect of the reference implementation: `scope.js` resolves the collection expression in the enclosing scope, the check (sveltejs/svelte#11170, commit 9b67ee18e) is meant for a store that a local variable shadows, and Svelte 4 accepted the program. sveltejs/svelte#18803 (commit 6be176df2) fixed the corresponding scope of the `{:else}` branch.

- [[req:store.sub.module-script]] It is an early error with code `store_invalid_subscription` if a store subscription occurs in the module script of a component, except where its name is a rune name and it is the callee of a call expression (step h of ClassifyDollarReferences).
- [[req:store.sub.module-script-rune-callee]] A reference in the module script to which this exception applies does not denote the store subscription, which is declared in the instance scope only (step i), and does not resolve to a binding. In runes mode it is a rune reference ([[ref:sec-rune-references]]): with `runes: true`, `import state from './x'; let count = $state(0);` in the module script declares a state variable, and `$state(0)` still gets the warning of [[ref:store.sub.rune-conflict]]. In legacy mode [[ref:state.rune.invalid-usage]] applies to it.

The meaning of such a call in legacy mode where [[ref:state.rune.invalid-usage]] does not reject it (for example `$inspect(1);` in the module script with `runes: false`) is implementation-defined.

- [[req:store.sub.module-file]] It is an early error with code `store_invalid_subscription_module` if a module (`.svelte.js`) contains a dollar reference `$name` whose `name` is declared at the top level of the module and `$name` is not a rune name. A dollar reference in a module whose store name is not declared at the top level of the module is an ordinary global reference.

> NOTE: The reference implementation does not report `store_invalid_subscription` for a store subscription in the module script that is an argument of a rune call (for example `const x = $state($count)`); the generated module then throws a `ReferenceError` when it is evaluated. This is a defect of the reference implementation: the exemption that sveltejs/svelte#10291 (commit 005ff894f) added is for the rune itself ("const state = $state(0) is valid"), but it tests only whether the parent node is a rune call, which an argument also satisfies.

> NOTE: The reference implementation also does not report `store_invalid_subscription` for a store subscription that is the first token of the module script (Annex F), and it does not report `store_invalid_scoped_subscription` for `$C` in the body of a class expression named `C`, because it does not declare that name (Annex F). It also does not report it for `$a` directly in the default slot content of a component with `let:a` (Annex F), and reports it for a store subscription in the discriminant of a `switch` statement when a case declares the name ([[ref:sec-annex-f-switch-discriminant]]). These are defects.

### Static semantics: warnings {#sec-store-subscriptions-warnings}

- [[req:store.sub.rune-conflict]] The compiler MUST emit a warning with code `store_rune_conflict` for each store subscription whose name is a rune name, whose store name is declared at the top level, whose parent node is a call expression, and where the runes option is not false.

> NOTE: `store_rune_conflict` signals a probable mistake: `$state(0)` when a variable `state` exists is a call of the store value, not the `$state` rune. A `svelte-ignore` comment suppresses it as any other warning ([[ref:sec-svelte-ignore]]); in the reference implementation it does not, because the warning is emitted before the comments are evaluated ([[ref:sec-annex-f-store-conflict-ignore]]).

## Runtime semantics: client {#sec-store-subscriptions-client}

Each component instance has a **subscription table** that maps each store subscription name *N* to a record with the fields `[[Store]]`, `[[Run]]`, `[[Unsubscribe]]` and `[[Source]]`, where `[[Run]]` is the subscriber of the current subscription or null and `[[Source]]` is a source ([[ref:sec-reactivity]]). Records are created on first use with `[[Store]]` and `[[Run]]` null, `[[Unsubscribe]]` a function that does nothing, and `[[Source]]` set to a new source with the value undefined whose equality function is SafeEquals ([[ref:sec-safeequals]]), not StrictEquals.

### StoreGet ( instance, N, store ) {#sec-storeget}

Evaluating a store subscription *N* with store name *S* performs StoreGet(the component instance, *N*, the value of the binding *S*).

```algorithm
StoreGet(instance, N, store)
1. If the implementation is in development mode, store is neither undefined nor null, and IsCallable(store.subscribe) is false, throw a runtime error with code `store_invalid_shape`.
2. Let record be the record of N in the subscription table of instance (created if absent).
3. If SameValue(record.[[Store]], store) is false and instance has not been destroyed, then
   a. Perform ? Call(record.[[Unsubscribe]], undefined).
   b. Set record.[[Store]] to store.
   c. If store is undefined or null, then
      i. Set the value of record.[[Source]] to undefined without notifying its dependents.
      ii. Set record.[[Run]] to null and record.[[Unsubscribe]] to a function that does nothing.
   d. Else,
      i. Set the value of record.[[Source]] to undefined without notifying its dependents. Let first be true.
      ii. Let run be a new function of one argument v that does: if record.[[Run]] is not run, do nothing; else if first is true, set the value of record.[[Source]] to v without notifying its dependents (see [[ref:store.sub.initial-sync-values]]); otherwise perform Set(record.[[Source]], v).
      iii. Set record.[[Run]] to run. Set record.[[Unsubscribe]] to ? Subscribe(store, run).
      iv. Set first to false.
4. If instance has been destroyed and store is neither undefined nor null, return the value obtained by subscribing to store, reading the value passed to run, and unsubscribing immediately.
5. Let value be Get(record.[[Source]]). If store is undefined or null, return undefined; otherwise return value.
```

- [[req:store.sub.initial-sync-values]] Values that the store passes to the subscriber synchronously during the first call to `subscribe` for a store value MUST be written to the source without notifying its dependents (step 3.d.ii of StoreGet). Such writes are therefore allowed during the evaluation of a derived (they are not unsafe mutations, [[ref:sec-reactivity]]), and the store subscription evaluates to the last of these values.
- [[req:store.sub.value]] Evaluating a store subscription MUST return the most recent value that the store that *S* holds passed to the subscriber of the current subscription; a call of the subscriber of an earlier subscription, for example by a store that is still setting a value when it is replaced, has no effect. A value passed after the call of `subscribe` that is equal to the one before it by SafeEquals is not stored, so after `0` the value `-0` reads as `0` ([[ref:store.sub.equality]]); this does not apply during server rendering ([[ref:store.sub.server]]).
- [[req:store.sub.update]] Reading a store subscription in a template expression, a derived or an effect MUST make it depend on the store: when the store calls the subscriber with a new value after the subscription was established, the dependents MUST be updated as if a source had been set.
- [[req:store.sub.equality]] The source of a store subscription MUST compare values with SafeEquals: when the store calls the subscriber again with the object it passed last, the dependents MUST be updated; when it calls it again with the same primitive value, or with `NaN` after `NaN`, they MUST NOT be updated.
- [[req:store.sub.subscribe-once]] All references to the same store subscription within one component instance MUST share one subscription: `subscribe` is called once per store value, however many references there are.
- [[req:store.sub.lazy]] The subscription MUST be established when the store subscription is first evaluated. A store subscription that is never evaluated (for example one inside a branch that is not rendered) MUST NOT call `subscribe`.
- [[req:store.sub.script-read]] A store subscription evaluated in the instance script reads the store's current value at that time; in particular, after `store.set(v)` or `$store = v`, a subsequent read returns `v`.
- [[req:store.sub.store-change]] When the store subscription is evaluated and the binding *S* now holds a different store, the previous subscription MUST be unsubscribed and the new store subscribed. When *S* is reassigned with an assignment in the component, the previous subscription MAY be unsubscribed immediately; the record then holds no store (`[[Store]]` and `[[Run]]` are null), so the next evaluation MUST subscribe to the store that *S* holds then, also when it is the previous store again.
- [[req:store.sub.nullish]] When *S* is `undefined` or `null`, the store subscription MUST evaluate to `undefined`, without error.
- [[req:store.sub.invalid-shape]] In development mode, evaluating a store subscription whose *S* is neither `undefined`, `null` nor an object with a callable `subscribe` MUST throw a runtime error with code `store_invalid_shape`.
- [[req:store.sub.unsubscribe-destroy]] When the component instance is destroyed, every subscription in its subscription table MUST be unsubscribed. What happens to the subscriptions that are left when an unsubscriber throws is implementation-defined (Annex E).
- [[req:store.sub.lifetime]] A subscription belongs to the component instance, not to the block that first evaluated it: destroying that block (for example an `{#if}` branch) MUST NOT unsubscribe, and evaluating the store subscription again when the block is recreated MUST NOT subscribe again.
- [[req:store.sub.destroyed]] A store subscription evaluated while or after its component instance is destroyed (for example in the teardown function of an effect) MUST return the current value of the store (through step 5 of StoreGet while its subscriptions are still active, which gives the value from before the batch when the store changed in the batch that destroys the instance, through step 4 once they have been removed), and an assignment to it MUST still call `set`.
- [[req:store.sub.per-instance]] Each component instance MUST have its own subscription table: two instances that read the same store subscribe separately.

Step 5 of StoreGet is a read of a source. A teardown function that runs in the flush that destroys the instance therefore reads the value from before the batch when the store changed in that batch, as for every source ([[ref:effect.teardown.values]]).

> NOTE: The reference implementation deviates from StoreGet in four ways, all defects ([[ref:sec-annex-f-store-change-back]], [[ref:sec-annex-f-store-replaced-late]], [[ref:sec-annex-f-store-change-async-first]], [[ref:sec-annex-f-store-nullish-destroyed]]). An assignment of another store unsubscribes but leaves the previous store in the record, so when that store is assigned again before the next evaluation, it is not subscribed again. The subscriber of a replaced store can still set the value, also on the server. A store that has not yet called its subscriber shows the value of the store before it. And after the instance has been destroyed, a store subscription whose store is `undefined` or `null` returns the last value of the previous store.

## Assignments to store subscriptions {#sec-store-subscription-assignment}

A store subscription may be the target of an assignment ([[ref:sec-assignments]]), including the expression of a `bind:` directive. Let *store* be the value of the binding *S*. In an assignment or update expression whose target is the store subscription, *S* is read before the right-hand side is evaluated: `$s = (s = other, 5)` calls `set` of the store that `s` held before.

- [[req:store.sub.assign]] `$name = v` MUST call `store.set(v)` and evaluate to `v`.
- [[req:store.sub.compound]] A compound or logical assignment `$name op= v` MUST compute the new value from the current value of the store subscription as ECMA-262 specifies for the operator, call `store.set` with it, and evaluate to it. When a logical assignment operator (`&&=`, `||=`, `??=`) short-circuits, it evaluates to the current value; whether `store.set` is then called with the current value is implementation-defined.
- [[req:store.sub.update-expression]] An update expression on a store subscription MUST compute its values as ECMA-262 specifies for [UpdateExpression evaluation](https://tc39.es/ecma262/#sec-update-expressions): let *old* be ? ToNumeric(the current value of the store subscription) and *new* be *old* plus or minus 1 (Number or BigInt arithmetic, according to the type of *old*). It MUST call `store.set(new)`. `$name++` and `$name--` evaluate to *old*; `++$name` and `--$name` evaluate to *new*.

> NOTE: The reference implementation applies `+` to the current value and the Number `1` or `-1` without ToNumeric. For a string value `'1'`, `$s++` then sets `'11'` and evaluates to `'1'`, and `--$s` on `'5'` sets `'5-1'`. For a BigInt value it throws a `TypeError`. This is a defect of the reference implementation: the same defect was fixed for `$state` in sveltejs/svelte#14485 (commit 945b625e9, for sveltejs/svelte#14484) and, for BigInt values, for deriveds on the server in sveltejs/svelte#17767 (commit 6aa7b9c64), and Svelte 4 evaluated the ECMAScript update expression itself.

- [[req:store.sub.mutate]] An assignment whose target is a member expression rooted at a store subscription (for example `$name.a = v` or `$name.count += 1`; a method call such as `$name.list.push(...)` is not an assignment) MUST perform the assignment on the current value of the store, read without creating a dependency, then call `store.set` with that (mutated) current value, and evaluate to the value of the assignment. When the evaluation of the assignment itself assigns *S*, which store is set, and with the value of which store, is implementation-defined (Annex E).
- [[req:store.sub.assign-pattern]] When a store subscription is in AssignedNames of a destructuring assignment target ([[ref:sec-assignednames]]), or is the head of a `for-in` or `for-of` statement, the value assigned to it MUST be assigned as by `$name = v`: `store.set(v)` is called, in the order in which ECMA-262 assigns the targets. A destructuring assignment evaluates to its right-hand side.

> NOTE: The reference implementation accepts a store subscription as the head of a `for-in` or `for-of` statement, but the generated code puts a call in the head (`for ($s() of ...)`), which is not a valid assignment target: it fails to load, or throws a `ReferenceError` when the statement runs. This is a defect of the reference implementation: `3-transform` handles assignment and update expressions only, and `Scope` does not record the head as an assignment.

- [[req:store.sub.each-item-mutation]] On the client, when the collection expression of an each block references a store subscription `$name`, an assignment or a `bind:` write whose target is a context binding of that block, or a member expression rooted at one, MUST, after performing the write, call `store.set` with the current value of `$name`, and MUST evaluate to the value that the assignment or update expression has in ECMA-262. When *S* is `undefined` or `null`, no `set` is called. When `$name` has not been evaluated by the component instance (for example in `{#each list ?? $name as item}`, where `list` is an array), the write MUST complete normally; whether `store.set` is called is then implementation-defined. In runes mode only member targets are possible ([[ref:scope.assign.each-item]]); in legacy mode, assigning the context binding writes the element of the collection ([[ref:sec-legacy-each-item-assignment]]) before `set` is called.

When the collection expression references more than one store subscription, which of them [[ref:store.sub.each-item-mutation]] applies to is implementation-defined. During server rendering, whether such a write calls `store.set` is implementation-defined; the reference implementation does not call it.

> NOTE: In the reference implementation, such an assignment or update expression evaluates to `undefined`, because the call that sets the store is the last element of the generated sequence expression (in legacy mode this happens for every each block, [[ref:sec-legacyeachitemassign]]). When `$name` has not been evaluated, the write throws a `TypeError` after it has been performed, because the subscription table has no record of `$name`. Both are defects ([[ref:sec-annex-f-each-item-value]], [[ref:sec-annex-f-store-each-unevaluated]]).

- [[req:store.sub.bind]] A `bind:` directive whose expression is `$name` (or a member expression rooted at `$name`) MUST write through these rules: setting the bound value calls `store.set`.
- [[req:store.sub.bind-component-mutation]] When a prop of a child component is bound to a store subscription (`<Child bind:form={$form} />`, [[ref:sec-bind-directive]]) and the child mutates the prop's value (an assignment whose target is a member expression rooted at the prop, on a value that is not a state proxy), the runtime MUST call `store.set` with the prop's current value, so that everything in the parent that reads `$form` is updated. The same holds when the prop is bound to a store subscription through the bound props of components in between ([[ref:bindable.mutation.notify]]). This is an exception to [[ref:props.mutate.plain]]: the same mutation of a prop bound to a binding that is not a store subscription (for example `$state.raw`) updates nothing.

## Runtime semantics: server {#sec-store-subscriptions-server}

- [[req:store.sub.server]] During server rendering, evaluating a store subscription MUST subscribe to the store (once per store value and component instance, as on the client) and return the most recent value that the store that *S* holds passed to the subscriber of the current subscription, also when that value is equal by SafeEquals to the one before it (after `0`, the value `-0` reads as `-0`: no source holds the value). When the component has finished rendering, every subscription it created MUST be unsubscribed; whether this is also done when the rendering of the component throws is implementation-defined (Annex E). Assignments to store subscriptions call `set` as on the client. In development mode, [[ref:store.sub.invalid-shape]] also applies during server rendering.

> NOTE: The reference implementation does not transform the default values in the parameters of a snippet block and in the context pattern of an each block on the server, so a store subscription there throws a `ReferenceError`. This is a defect ([[ref:sec-annex-f-server-pattern-defaults]]).
