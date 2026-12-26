---
id: sec-state-proxies
title: Deeply reactive state proxies
---

A **state proxy** is an ECMAScript Proxy exotic object ([ECMA-262, Proxy Object Internal Methods](https://tc39.es/ecma262/#sec-proxy-object-internal-methods-and-internal-slots)) created by `CreateStateProxy` for a plain object or an array. Each own data property of the proxy is backed by a source, so that reactions depend on exactly the properties they read. The proxy never writes to its target object: the target only supplies the initial values.

This clause specifies the client runtime. On the server, `$state` does not create proxies ([[ref:sec-state-runtime-server]]) and the requirements of this clause do not apply, except where stated.

## State proxy records {#sec-state-proxy-records}

A state proxy `P` has the following internal slots, in addition to those of a Proxy exotic object:

| Slot | Value |
|---|---|
| `[[Target]]` | The object the proxy was created for. |
| `[[Sources]]` | An ordered map from property keys to sources, initially empty. Entries are appended in the order they are created and never removed. |
| `[[Version]]` | A source whose value is an integer. It is incremented whenever a property is added to or deleted from `P`. |
| `[[IsArray]]` | true if `[[Target]]` is an Array exotic object. |

`~missing~` is a value distinct from every ECMAScript value. A source of `[[Sources]]` whose value is `~missing~` stands for a property that `P` does not have (it was deleted, truncated, or read before it existed).

### IsStateProxy ( value ) {#sec-isstateproxy}

```algorithm
IsStateProxy(value)
1. If value is not an Object, return false.
2. Let marker be the private property key that the implementation uses to recognize state proxies (a Symbol not reachable by the program).
3. Return ? HasProperty(value, marker).
```

The `[[Has]]` internal method of a state proxy returns true for the marker key (without creating a source). Consequently `IsStateProxy` is true for a state proxy, and also for any object whose `[[Has]]` reaches a state proxy for that key: for example a user `Proxy` whose target is a state proxy and whose handler has no `has` trap (or forwards it), or an ordinary object whose prototype is a state proxy.

- [[req:state.proxy.idempotent-wrapper]] `CreateStateProxy(w)` MUST return `w` when `w` is a user `Proxy` whose target is a state proxy and whose handler does not define `has`: `$state(new Proxy(p, {}))` and assigning that wrapper to a `$state` variable or to a property of a state proxy store the wrapper itself. A user `Proxy` whose target is a plain object is proxied as usual.

### CreateStateProxy ( value ) {#sec-createstateproxy}

```algorithm
CreateStateProxy(value)
1. If value is not an Object, or IsCallable(value) is true, return value.
2. If ? IsStateProxy(value) is true, return value.
3. If ? HasProperty(value, componentMarker) is true, where componentMarker is the private property key that the implementation uses to recognize the exports object of a component instance (the value returned by mount or hydrate, or bound with bind:this to a component), return value.
4. Let proto be ! value.[[GetPrototypeOf]]().
5. If proto is not %Object.prototype% and proto is not %Array.prototype%, return value.
6. Let P be a new state proxy with [[Target]] value, an empty [[Sources]], [[Version]] CreateSource(0), and [[IsArray]] true if value is an Array exotic object and false otherwise.
7. If P.[[IsArray]] is true, then
   a. Append (“length”, CreateSource(value.length)) to P.[[Sources]].
8. Return P.
```

- [[req:state.proxy.proxyable]] `CreateStateProxy` MUST return a new state proxy for an object whose prototype is `Object.prototype` or `Array.prototype` (object literals, array literals, `JSON.parse` results), including frozen objects.
- [[req:state.proxy.non-proxyable]] `CreateStateProxy` MUST return its argument unchanged for primitives, `null`, class instances, objects created with `Object.create` with another prototype (including `Object.create(null)`), and built-in objects such as `Date`, `Map`, `Set`, functions (whatever their prototype) and DOM nodes.
- [[req:state.proxy.component-exports]] `CreateStateProxy` MUST return its argument unchanged for the exports object of a component instance, and for a user `Proxy` of it whose handler does not define `has` (step 3).
- [[req:state.proxy.idempotent]] `CreateStateProxy(p)` MUST return `p` when `p` is a state proxy. Consequently `$state(p)` and assigning `p` to a `$state` variable or to a property of a state proxy store `p` itself.
- [[req:state.proxy.distinct]] Each call of `CreateStateProxy` with a proxyable object creates a new state proxy: two `$state` declarations initialized with the same object hold two different proxies with independent sources, and changes made through one are not observed through the other.
- [[req:state.proxy.target-unchanged]] Writing a property of a state proxy, adding one or deleting one MUST NOT modify the target object.
- [[req:state.proxy.identity]] A state proxy is not the same value as its target (`proxy !== target`).

## Property sources {#sec-state-proxy-property-sources}

### CreatePropertySource ( P, key, value ) {#sec-createpropertysource}

```algorithm
CreatePropertySource(P, key, value)
1. Let s be CreateSource(value), created as if by the reaction in which P was created: it is not a dependency of the currently running reaction, and CheckMutation treats it as created when P was created.
2. Append (key, s) to P.[[Sources]].
3. Return s.
```

### IsTrackedOwnProperty ( P, key ) {#sec-istrackedownproperty}

```algorithm
IsTrackedOwnProperty(P, key)
1. Let desc be ! P.[[Target]].[[GetOwnProperty]](key).
2. Return true if desc is not undefined and desc.[[Writable]] is true, and false otherwise.
```

A property of the target that is inherited, an accessor property, or a non-writable data property is an **untracked property** until a source is created for its key: reads are forwarded to the target and record no dependency on the property (the getter of an accessor property records its own), and assignments do not create a source. A source is created, and the property is tracked from then on, when the property is deleted ([[ref:state.proxy.delete]], [[ref:state.proxy.delete-inherited-key]]) or defined with `Object.defineProperty` ([[ref:state.proxy.define-value]]), and when an inherited property is assigned ([[ref:state.proxy.set-inherited-key]]).

## Proxy internal methods {#sec-state-proxy-internal-methods}

The internal methods of a state proxy that are not listed below (`[[GetPrototypeOf]]`, `[[IsExtensible]]`, `[[PreventExtensions]]`) behave as for a Proxy exotic object without the corresponding trap: they are forwarded to `[[Target]]`.

### StateProxyGet ( P, key, receiver ) {#sec-stateproxyget}

The `[[Get]]` internal method of a state proxy `P`, called with `key` and `receiver`, returns `? StateProxyGet(P, key, receiver)`.

```algorithm
StateProxyGet(P, key, receiver)
1. Let target be P.[[Target]].
2. Let s be the source of key in P.[[Sources]], or undefined.
3. Let exists be ! HasProperty(target, key).
4. If s is undefined and (exists is false or IsTrackedOwnProperty(P, key) is true), then
   a. If exists is true, let initial be CreateStateProxy(! Get(target, key)), performed as if by the reaction in which P was created (as in step 1 of [[ref:sec-createpropertysource]]); otherwise let initial be ~missing~.
   b. Set s to CreatePropertySource(P, key, initial).
5. If s is not undefined, then
   a. Let v be Get(s).
   b. If v is ~missing~, return undefined.
   c. Return v.
6. Return ? Reflect.get(target, key, receiver).
```

- [[req:state.proxy.get-deep]] Reading a property whose value is a plain object or array returns a state proxy for it; repeated reads of the property return the same proxy until the property is assigned.
- [[req:state.proxy.get-deep-tracked]] The sources of the state proxy that the first read of such a property creates MUST NOT be owned by the reaction that reads it (step 4.a): a reaction that did not create the outer proxy and reads the nested one for the first time depends on what it reads of it, so that `p.a.push(4)` re-runs a reaction that read `p.a.length`.
- [[req:state.proxy.get-tracking]] Reading an own writable data property of a state proxy in a reaction makes the reaction depend on that property only: assigning another property does not re-run it.
- [[req:state.proxy.get-missing]] Reading a property that the proxy does not have returns `undefined` and makes the reaction depend on that property, so that adding the property later re-runs the reaction.
- [[req:state.proxy.get-accessor]] Reading an accessor property of the target calls its getter with the proxy as `this`, so that the state read by the getter is tracked.

> NOTE: Without the qualification of step 4.a, the [[Version]] and `length` sources of the nested proxy would be owned by the reaction that first reads the property (step 3 of [[ref:sec-createsource]]), Get of them would record no dependency, and that reaction would not run again when the nested proxy changes. The reference implementation creates the nested proxy as it creates the property source, with the reaction in which the outer proxy was created (`with_parent` in `proxy.js`); it does the same in step 4.a.i of [[ref:sec-stateproxyhas]] and step 7.b of [[ref:sec-stateproxyset]], but not in step 6.a.ii of [[ref:sec-stateproxyset]], which this document follows.

### StateProxySet ( P, key, value, receiver ) {#sec-stateproxyset}

The `[[Set]]` internal method of a state proxy `P` returns `? StateProxySet(P, key, value, receiver)`.

```algorithm
StateProxySet(P, key, value, receiver)
1. Perform ? CheckMutation(P.[[Version]]).
2. Let target be P.[[Target]].
3. Let s be the source of key in P.[[Sources]], or undefined.
4. Let has be true if ! target.[[GetOwnProperty]](key) is not undefined, or if InheritedWriteIgnored(P, key) is true; otherwise false.
5. If P.[[IsArray]] is true and key is "length", then
   a. Let newLen be ? ToUint32(value).
   b. Let numberLen be ? ToNumber(value).
   c. If SameValueZero(newLen, numberLen) is false, throw a RangeError exception.
   d. Set value to newLen.
   e. Let ls be the source of "length" in P.[[Sources]].
   f. Let removed be false.
   g. For each integer i such that value ≤ i < the value of ls, in ascending order, do
      i. Let k be ! ToString(i).
      ii. If k has a source in P.[[Sources]], then
          1. If the value of that source is not ~missing~, set removed to true.
          2. Set that source to ~missing~.
      iii. Else, if ! HasProperty(target, k) is true, then
          1. Perform CreatePropertySource(P, k, ~missing~).
          2. Set removed to true.
   h. If removed is true, perform Set(P.[[Version]], the value of P.[[Version]] + 1).
6. If s is undefined, then
   a. If has is false or IsTrackedOwnProperty(P, key) is true, then
      i. Set s to CreatePropertySource(P, key, undefined).
      ii. Perform Set(s, CreateStateProxy(value)).
7. Else,
   a. Set has to true if the value of s is not ~missing~, and false otherwise.
   b. Perform Set(s, CreateStateProxy(value)), where CreateStateProxy is performed as if by the reaction in which P was created.
8. Let desc be ! target.[[GetOwnProperty]](key).
9. If desc is an accessor property descriptor whose [[Set]] is not undefined, perform ? Call(desc.[[Set]], receiver, « value »).
10. If has is false, then
    a. If P.[[IsArray]] is true and key is an array index ([ECMA-262](https://tc39.es/ecma262/#array-index)), then
       i. Let n be ! ToNumber(key).
       ii. If n ≥ the value of the "length" source, perform Set(the "length" source, n + 1).
    b. Perform Set(P.[[Version]], the value of P.[[Version]] + 1).
11. Return true.
```

In steps 5, 6, 7 and 10, `Set` on sources owned by `P` does not perform `CheckMutation` again (it was performed in step 1).

> NOTE: As for an ordinary array, a String key that is not an array index (for example `'01'`, `' 1 '`, `'1e1'` or `''`) does not change the length in step 10.a. The reference implementation applies `Number` to every String key and extends the length whenever the result is an integer at or beyond it, so `a['01'] = 1` on an empty array state proxy gives the length 2 and `a['1e1'] = 1` the length 11, while the server, where the array is an ordinary one, keeps the length 0. This is a defect of the reference implementation ([[ref:sec-annex-f-array-index-key]]); the test `04-state/array-non-index-key-length` is an expected failure.

> NOTE: Step 5.h makes a reaction that enumerated the keys of the array through `Reflect.ownKeys` or `Object.getOwnPropertyNames`, which read only `P.[[Version]]` ([[ref:sec-stateproxyownkeys]]), run again when the truncation removes elements, as [[ref:state.proxy.ownkeys]] requires and as a deletion does ([[ref:sec-stateproxydelete]]). The reference implementation has no step 5.h, so such a reaction keeps the removed keys; `Object.keys` is not affected, since it also reads the property descriptor of each key. This is a defect of the reference implementation ([[ref:sec-annex-f-array-truncate-keys]]); the test `04-state/array-truncate-own-keys` is an expected failure.

> NOTE: Steps 5.a to 5.d convert the new length as `ArraySetLength` does for an ordinary array ([ECMA-262](https://tc39.es/ecma262/#sec-arraysetlength)). The reference implementation omits them: it stores the assigned value itself as the length, although its own code types the length source as `Source<number>`, and clears the indices by counting from that value with `+= 1`, although its comment (40c295638, sveltejs/svelte#10268) says "clear all signals with index >= value". So `a.length = '0'` makes `a.length` the string `'0'` and leaves index 1 present (the counter becomes `'01'`, a string concatenation), and `a.length = 1.5` stores `1.5` without throwing and clears no index, `a.length = NaN` stores `NaN`, and `a.length = -1` stores `-1` without throwing and removes every element. The array is then inconsistent (`1 in a` while the length is zero), and the server, where the array is an ordinary one, behaves differently. No upstream issue was found. The tests `04-state/array-length-string` and `04-state/array-length-negative-throws` (client mode; it assigns `-1` and `NaN`) are expected failures of the reference implementation.

- [[req:state.proxy.set-deep]] A plain object or array assigned to a property of a state proxy is stored as a state proxy (`CreateStateProxy`), so it is deeply reactive.
- [[req:state.proxy.set-notify]] Assigning a property re-runs the reactions that read that property, and, if the property did not exist, the reactions that enumerated the keys of the proxy or tested for the property with `in`. A reaction that read or tested the property while it was an untracked property ([[ref:sec-istrackedownproperty]]), such as an inherited one, does not depend on it and is not re-run.
- [[req:state.proxy.set-accessor]] Assigning an accessor property of the target calls its setter with the proxy as `this`.
- [[req:state.proxy.set-non-writable]] Assigning a non-writable data property of the target has no effect while the property is untracked ([[ref:sec-istrackedownproperty]]). Once the property was defined or deleted through the proxy it has a source, and an assignment stores the value. If that property is also non-configurable (for example a property of a frozen object) and the assigned value is not SameValue to its current value, the `true` returned by step 11 violates an invariant of the `[[Set]]` internal method of Proxy objects ([ECMA-262](https://tc39.es/ecma262/#sec-proxy-object-internal-methods-and-internal-slots-set-p-v-receiver)) and the assignment throws a `TypeError`; otherwise the assignment does not throw.
- [[req:state.proxy.set-assignment-value]] An assignment expression whose target is a property of a state proxy evaluates to its right operand, as in ECMAScript, even though the stored value is a state proxy.
- [[req:state.proxy.set-inherited-key]] Assigning a property whose name is the name of an inherited writable data property (for example `toString` or `constructor` on an object, `map` on an array) MUST create an own property of the proxy, as for an ordinary object, unless the target is not extensible.

> NOTE: Assigning a new key on a state proxy whose target is not extensible (for example `$state(Object.freeze({ a: 1 }))`) succeeds: step 6 creates a source, and the invariants of the `[[Set]]` internal method of Proxy objects constrain only existing properties of the target. Reading the key then returns the value, but `Object.keys`, `Reflect.ownKeys`, `for`-`in` and `Object.getOwnPropertyDescriptor` of the key throw a `TypeError`, because the results of [[ref:sec-stateproxyownkeys]] and of [[ref:sec-stateproxygetownproperty]] violate the invariants of `[[OwnPropertyKeys]]` and `[[GetOwnProperty]]` for a non-extensible target. The reference implementation behaves the same.

#### InheritedWriteIgnored ( P, key ) {#sec-inheritedwriteignored}

```algorithm
InheritedWriteIgnored(P, key)
1. Let target be P.[[Target]].
2. If ! HasProperty(target, key) is false, or ! target.[[GetOwnProperty]](key) is not undefined, return false.
3. If ! target.[[IsExtensible]]() is false, return true.
4. Let desc be the property descriptor of key on the first object of the prototype chain of target that has key as an own property.
5. Return true if desc is an accessor property descriptor or desc.[[Writable]] is false, and false otherwise.
```

A write for which it returns true (for example of `__proto__`, or of `toString` on a proxy of a frozen object) has no effect.

> NOTE: The reference implementation uses HasProperty in step 4, so step 6.a is false for an inherited key and the assignment is silently ignored: after `obj.toString = f`, `obj.toString` is still `Object.prototype.toString`. This is a bug, reported in sveltejs/svelte#18942 (open; a fix is proposed in sveltejs/svelte#18953): the value is lost without an error, and the server, where the object is an ordinary one, keeps it. The trap wrote such values to the target until sveltejs/svelte#12916 (0812b1010) stopped writing to the target. The comment of the corresponding check in the `get` trap shows that skipping inherited keys was meant to avoid creating sources for methods that are read. The test `04-state/proxy-set-inherited-key` is an expected failure of the reference implementation.

### StateProxyHas ( P, key ) {#sec-stateproxyhas}

The `[[HasProperty]]` internal method of a state proxy `P` returns `StateProxyHas(P, key)`, except for the key used by [[ref:sec-isstateproxy]], for which it returns true.

```algorithm
StateProxyHas(P, key)
1. Let target be P.[[Target]].
2. Let s be the source of key in P.[[Sources]], or undefined.
3. Let has be true if s is not undefined and the value of s is not ~missing~, or if ! HasProperty(target, key) is true; otherwise false.
4. If s is not undefined, or a reaction is running and (has is false or IsTrackedOwnProperty(P, key) is true), then
   a. If s is undefined, then
      i. If has is true, let initial be CreateStateProxy(! Get(target, key)), performed as if by the reaction in which P was created (as in step 1 of [[ref:sec-createpropertysource]]); otherwise let initial be ~missing~.
      ii. Set s to CreatePropertySource(P, key, initial).
   b. If Get(s) is ~missing~, return false.
5. Return has.
```

- [[req:state.proxy.has]] `key in proxy` evaluated in a reaction makes the reaction depend on `key`, so that adding or deleting that property re-runs it, unless `key` names an untracked property ([[ref:sec-istrackedownproperty]]) at that time.

### StateProxyGetOwnProperty ( P, key ) {#sec-stateproxygetownproperty}

The `[[GetOwnProperty]]` internal method of a state proxy `P` returns `StateProxyGetOwnProperty(P, key)`.

```algorithm
StateProxyGetOwnProperty(P, key)
1. Perform StateProxyHas(P, key).
2. Let desc be ! P.[[Target]].[[GetOwnProperty]](key).
3. Let s be the source of key in P.[[Sources]], or undefined.
4. If s is not undefined, then
   a. Let v be Get(s).
   b. If v is ~missing~, return undefined.
   c. If desc is a data property descriptor, return a copy of desc whose [[Value]] is v.
   d. Return PropertyDescriptor { [[Value]]: v, [[Writable]]: true, [[Enumerable]]: true, [[Configurable]]: true }.
5. Return desc.
```

- [[req:state.proxy.descriptor]] The property descriptor of a property added through the proxy is a data descriptor that is writable, enumerable and configurable, with the current value. If the target is not extensible, getting the descriptor throws a `TypeError` instead: that result violates an invariant of the `[[GetOwnProperty]]` internal method of Proxy objects (see the note of [[ref:sec-stateproxyset]]).

### StateProxyDefineOwnProperty ( P, key, desc ) {#sec-stateproxydefineownproperty}

The `[[DefineOwnProperty]]` internal method of a state proxy `P` returns `? StateProxyDefineOwnProperty(P, key, desc)`.

```algorithm
StateProxyDefineOwnProperty(P, key, desc)
1. If desc does not have a [[Value]] field, or desc.[[Configurable]] is false, or desc.[[Enumerable]] is false, or desc.[[Writable]] is false, throw a runtime error with code state_descriptors_fixed.
2. If P.[[IsArray]] is true and key is "length", return ? StateProxySet(P, key, desc.[[Value]], P).
3. Perform ? CheckMutation(P.[[Version]]).
4. Let s be the source of key in P.[[Sources]], or undefined.
5. If s is undefined, then
   a. Let has be true if ! P.[[Target]].[[GetOwnProperty]](key) is not undefined, and false otherwise.
   b. Set s to CreatePropertySource(P, key, undefined).
6. Else, let has be true if the value of s is not ~missing~, and false otherwise.
7. Perform Set(s, CreateStateProxy(desc.[[Value]])).
8. If has is false, perform step 10.a of StateProxySet(P, key, desc.[[Value]], P), and perform Set(P.[[Version]], the value of P.[[Version]] + 1).
9. Return true.
```

- [[req:state.proxy.define-fixed]] `Object.defineProperty` on a state proxy with an accessor descriptor, or with a descriptor whose `configurable`, `enumerable` or `writable` field is `false`, MUST throw a runtime error with code `state_descriptors_fixed`. `Object.freeze(proxy)` on a proxy that has at least one property therefore throws this error, or a `TypeError` if the own properties of the proxy and of the target differ because one was added or deleted through the proxy: `Object.freeze` first makes the target not extensible, and the keys of the proxy then violate an invariant of the `[[OwnPropertyKeys]]` internal method of Proxy objects. Absent fields are not `false`.
- [[req:state.proxy.define-value]] `Object.defineProperty` on a state proxy with a data descriptor that is not rejected by step 1 MUST store the descriptor's value as an assignment does: the value is stored as a state proxy if proxyable, and a new key re-runs the reactions that enumerate the keys of the proxy. Unlike an assignment, it replaces an accessor property of the target without calling its setter.

> NOTE: The reference implementation stores the descriptor's value without `CreateStateProxy` when the key has no source yet, but with it when it has one (both since sveltejs/svelte#12916, 0812b1010), so whether the stored value is reactive depends on whether the property was read before. It does not increment `[[Version]]` when the key is new, nor when the key was deleted and its source holds the deleted marker, so `Object.keys` readers are not re-run (a fix for both is proposed in sveltejs/svelte#19065, open), and it does not update the length of an array when an index beyond it is defined. It also has no step 2: defining `length` on an array state proxy (`Object.defineProperty(a, 'length', { value: 1 })`) only stores the new value in the length source, so the length and the readers of the length are updated, but the elements at the removed indices stay present (`1 in a` is true, `a[2]` is the old element and `Object.keys(a)` still lists them). Step 3 was added by sveltejs/svelte#19405 (c47729b81), which treats a definition as a write like any other. The tests `04-state/proxy-define-property-as-set` and `04-state/proxy-define-property-array-length-removes` are expected failures of the reference implementation; the tests `04-state/proxy-define-property-existing-key`, `04-state/proxy-define-property-replaces-accessor` and `04-state/proxy-define-property-array-length` cover the cases where it conforms.

### StateProxyDelete ( P, key ) {#sec-stateproxydelete}

The `[[Delete]]` internal method of a state proxy `P` returns `? StateProxyDelete(P, key)`.

```algorithm
StateProxyDelete(P, key)
1. Perform ? CheckMutation(P.[[Version]]).
2. Let s be the source of key in P.[[Sources]], or undefined.
3. If s is undefined, then
   a. If ! HasProperty(P.[[Target]], key) is true, then
      i. Perform CreatePropertySource(P, key, ~missing~).
      ii. Perform Set(P.[[Version]], the value of P.[[Version]] + 1).
4. Else,
   a. Perform Set(s, ~missing~).
   b. Perform Set(P.[[Version]], the value of P.[[Version]] + 1).
5. Return true.
```

- [[req:state.proxy.delete]] Deleting an own property of the proxy, other than the properties of [[ref:state.proxy.delete-non-configurable]], makes it absent (`in` is false, it is not enumerated, reading it returns `undefined`) and re-runs the reactions that read it, tested it with `in`, or enumerated the keys of the proxy, except those that read or tested it while it was an untracked property ([[ref:sec-istrackedownproperty]]). The target is unchanged.
- [[req:state.proxy.delete-inherited-key]] Deleting a property that the target only inherits (for example `toString` of an object or `at` of an array) MUST hide it: `in` is false and reading it returns `undefined` until the property is assigned. The prototype is unchanged, and `delete` evaluates to `true`.

> NOTE: This differs from an ordinary object, on which deleting an inherited property has no effect, and therefore from the server, where the object is an ordinary one: step 3.a uses HasProperty, not `[[GetOwnProperty]]`. In the same way, deleting an own property that shadows an inherited one leaves `undefined`, not the inherited value. A reaction that read the inherited property before is not re-run by the deletion, because the property was not tracked. Whether the reference implementation intends this is not known: the check `prop in target` of its `deleteProperty` trap was last changed by sveltejs/svelte#13008 (cb4f82f81), which only makes the deletion of a missing property succeed; this document specifies the behavior of the reference.

- [[req:state.proxy.delete-non-configurable]] Deleting a non-configurable own property of the target, or any own property of a target that is not extensible (for example a property of a frozen object, or of `Object.preventExtensions({ a: 1 })`), throws a `TypeError`: the `true` returned by step 5 violates an invariant of the `[[Delete]]` internal method of Proxy objects ([ECMA-262](https://tc39.es/ecma262/#sec-proxy-object-internal-methods-and-internal-slots-delete-p)). The effects of steps 3 and 4 have already happened when the error is thrown; how the proxy behaves for that key afterwards is implementation-defined ([[ref:sec-annex-e-04-state]]).

### StateProxyOwnKeys ( P ) {#sec-stateproxyownkeys}

The `[[OwnPropertyKeys]]` internal method of a state proxy `P` returns `StateProxyOwnKeys(P)`.

```algorithm
StateProxyOwnKeys(P)
1. Perform Get(P.[[Version]]).
2. Let keys be a new empty List.
3. For each key k of ! P.[[Target]].[[OwnPropertyKeys]](), do
   a. If k has no source in P.[[Sources]], or its source's value is not ~missing~, append k to keys.
4. For each entry (k, s) of P.[[Sources]], in order, do
   a. If the value of s is not ~missing~ and ! P.[[Target]].[[GetOwnProperty]](k) is undefined, append k to keys.
5. Return keys.
```

- [[req:state.proxy.ownkeys]] Enumerating the keys of a state proxy (`Object.keys`, `for...in`, spread, `JSON.stringify`) in a reaction makes the reaction depend on the set of keys, so that adding or deleting a property re-runs it.
- [[req:state.proxy.ownkeys-order]] The keys of the target that have not been deleted MUST come first, in the target's order, followed by the keys added through the proxy.

The relative order of keys added through the proxy is implementation-defined ([[ref:sec-annex-e-04-state]]); in the reference implementation it is the order in which their sources were created, which can differ from the order of addition when a key was read before it was added.

### StateProxySetPrototypeOf ( P, V ) {#sec-stateproxysetprototypeof}

The `[[SetPrototypeOf]]` internal method of a state proxy `P` returns `? StateProxySetPrototypeOf(P, V)`.

```algorithm
StateProxySetPrototypeOf(P, V)
1. Throw a runtime error with code state_prototype_fixed.
```

- [[req:state.proxy.prototype-fixed]] `Object.setPrototypeOf(proxy, v)` and `Reflect.setPrototypeOf(proxy, v)` MUST throw a runtime error with code `state_prototype_fixed`, for every `v` that is an Object or `null`. (For any other `v` these functions throw a `TypeError` themselves, before the internal method is called.)
- [[req:state.proxy.prototype]] `Object.getPrototypeOf(proxy)` is the prototype of the target, and `Array.isArray(proxy)` is true if and only if the target is an array.

## Arrays {#sec-state-proxy-arrays}

An array state proxy has a source for `length` from its creation. The methods of `Array.prototype` are not replaced: calling `proxy.push(x)` performs the ordinary `Array.prototype.push` algorithm on the proxy, so its effect is the sequence of `[[Get]]`, `[[Set]]`, `[[Has]]` and `[[Delete]]` operations that algorithm performs.

- [[req:state.array.length]] Assigning an index at or beyond the length increases the `length` of the proxy to that index plus one; reactions that read `length` re-run.
- [[req:state.array.truncate]] Assigning a smaller `length` makes the elements at the removed indices absent; reactions that read them re-run.
- [[req:state.array.length-coercion]] The value assigned to `length` is converted as for an ordinary array (step 5 of [[ref:sec-stateproxyset]]): `a.length = '0'` sets the length to the number `0` and removes every element, and assigning a value that is not an array length (such as `1.5`, `-1` or `NaN`) throws a `RangeError` and changes nothing.
- [[req:state.array.methods]] The mutating methods `push`, `pop`, `shift`, `unshift`, `splice`, `sort`, `reverse`, `fill` and `copyWithin`, called on an array state proxy, MUST produce the same array contents as on an ordinary array (apart from two consequences of [[ref:sec-stateproxyset]]: plain objects and arrays are stored as state proxies, [[ref:state.array.elements-proxied]], and an element that is assigned a value equal to its own by `===` can keep its value, so that `0` need not become `-0`, [[ref:state.equality.strict]]), and re-run the reactions that read the affected elements or the length.
- [[req:state.array.non-mutating]] Non-mutating methods (`map`, `filter`, `slice`, `includes`, `join`, iteration, ...) called in a reaction make it depend on the elements and length they read.
- [[req:state.array.elements-proxied]] Plain objects and arrays added to an array state proxy (by index assignment or by a method) are stored as state proxies.

## Cycles and sharing {#sec-state-proxy-cycles}

- [[req:state.proxy.cycle]] A state proxy may contain itself, directly or indirectly; reading through the cycle returns the same proxies (`p.self === p` after `p.self = p`).

> NOTE: Because each property source creates its own proxy for a plain object found in the target, an object that occurs at two places of the initial value is proxied twice: after `const s = $state({ a: o, b: o })`, `s.a !== s.b`, and changes made through `s.a` are not observed through `s.b`.

- [[req:state.proxy.shared-initial]] Two properties of the initial value of a state proxy that refer to the same plain object yield different state proxies.
