---
id: sec-state-fields
title: State fields of classes
---

Class instances are never turned into state proxies ([[ref:sec-createstateproxy]]). Instead, a class declares reactive properties with **state fields**. This clause applies to classes in components in runes mode and in Svelte modules; it applies equally to class declarations and class expressions.

## Static semantics: state field declarations {#sec-state-field-declarations}

A **state field declaration** of a class `C` is one of:

1. a class field of `C` (a `PropertyDefinition`) that is not static and not computed, whose value is a rune call of a state creation rune; its key is an identifier, a private identifier, a string literal or a numeric literal;
2. an expression statement of the body of the constructor of `C` (not nested in a block or a function) whose expression is an assignment with operator `=`, whose left operand is `this.name`, `this.#name` or `this[literal]`, and whose right operand is a rune call of a state creation rune.

The **name** of a state field, and of any other non-computed class member, is the identifier name, the private name including its `#`, or the value of the literal converted to a String. A computed member, and a member expression on `this`, whose key is a `Literal` (of any type: `['x']`, `[1]`, `[null]`) is named in the same way. A member is **private** if its key is a private identifier. Two names are the same only if both are private or neither is: the property `'#x'` is not the private member `#x`. The **rune** of a state field is the rune of its rune call; this clause specifies `$state` and `$state.raw` fields, and [[ref:sec-derived]] specifies `$derived` and `$derived.by` fields.

- [[req:state.field.forms]] Each of the following MUST be accepted as a state field declaration: `x = $state(v)`, `#x = $state(v)`, `'aria-pressed' = $state(v)`, `0 = $state(v)`, and, in the constructor, `this.x = $state(v)`, `this.#x = $state(v)` (where `#x` is declared by the class) and `this['x'] = $state(v)`.
- [[req:state.field.constructor-position]] A state field declaration in the constructor need not be the first statement of the constructor body; it may follow `super(...)` and other statements.

The placement of the rune call itself is checked by [[ref:sec-isvalidstateruneplacement]]:

- [[req:state.field.invalid-static]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the value of a static class field.
- [[req:state.field.invalid-computed]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the value of a computed class field (`['x'] = $state(0)`), or the right operand of an assignment to a computed member of `this` whose property is not a literal (`this[key] = $state(0)`).
- [[req:state.field.invalid-nested]] It is a compile error with code `state_invalid_placement` if an assignment `this.x = $state(...)` is inside a block, a nested function or a method other than the constructor.
- [[req:state.field.invalid-operator]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the right operand of a compound assignment (`this.x += $state(0)`), of an assignment to a member of an object other than `this`, or of an assignment that is itself the right operand of another assignment (`this.y = this.x = $state(0)`).

## Static semantics: early errors {#sec-state-fields-early-errors}

- [[req:state.field.duplicate]] It is a compile error with code `state_field_duplicate` if a class has two state field declarations with the same name, whether in the class body, in the constructor, or one in each. This error is reported instead of `state_field_invalid_assignment`, and instead of the `duplicate_class_field` that two class fields with the same name would otherwise cause ([[ref:sec-checkduplicateclassmembers]]).
- [[req:state.field.invalid-assignment]] It is a compile error with code `state_field_invalid_assignment` if the constructor of a class contains, before (in source order) the constructor's state field declaration of name `n`, an assignment or update expression whose target is `this.n` (or `this[literal]` with the same name), and that expression is not inside a nested function. The parameters of the constructor, and the superclass and the computed keys of a class nested in the constructor, are part of the constructor. The initializer of a class field and a class static block of a nested class are not, because `this` is another object there. An assignment inside the declaration itself (`this.x = $state(this.x = 1)`) is not before it. A destructuring assignment and the head of a `for`-`in` or `for`-`of` statement are not considered: `[this.x] = [1]` is not an error. Reading the field before its declaration is not an error.

> NOTE: The reference implementation rejects an assignment in an initializer or a static block of a class that is itself inside a constructor, when that class declares the field in its own constructor, and accepts an assignment in a computed key of a class nested in the constructor. These are defects ([[ref:sec-annex-f-state-field-nested-initializer]], [[ref:sec-annex-f-state-field-nested-key]]).

- [[req:state.field.invalid-assignment-field]] It is a compile error with code `state_field_invalid_assignment` if a class has a non-static, computed class field whose key is a `Literal` with the name `n` (for example `['x'] = 1`, or `[null] = 1` before `null = $state(0)`), that has an initializer, and that precedes (in source order) the state field declaration of name `n`, whether that declaration is a class field or is in the constructor. A computed field without an initializer (`['x'];`) is not an error.
- [[req:state.field.invalid-assignment-field-after]] A computed class field with a literal key and an initializer that follows the state field declaration of the same name in the class body (`x = $state(0); ['x'] = 1;`) MUST be accepted.

> NOTE: In that order the computed field defines an own data property of each instance that hides the accessor of the state field on the client ([[ref:sec-state-fields-runtime-client]]), so reading `instance.x` returns the value of the computed field and is not reactive. The reference implementation accepts the class, but its client compiler omits from the output every class field that has the same key text as a state field, including computed and static fields, so there the computed field does not exist on the client; its server compiler keeps it. This is a defect of the reference implementation; the tests `04-state/field-computed-literal-after-kept` and `04-state/field-static-after-kept` are expected failures on the client.

- [[req:state.field.invalid-assignment-field-identifier-key]] A computed class field whose key is not a literal (for example `[x] = 1`, where `x` is a variable, or `` [`x`] = 1 ``) is not considered by [[ref:state.field.invalid-assignment-field]]: its name is only known at run time, and it MUST NOT cause `state_field_invalid_assignment`.

> NOTE: The reference implementation (`PropertyDefinition.js` in phase 2-analyze, from sveltejs/svelte#15820, d103adff9) takes the name of a computed key that is an `Identifier` to be the identifier's name, so `const x = 'y'; class A { [x] = 1; x = $state(0); }` is rejected with `state_field_invalid_assignment` although the computed field is named `y`. This is a bug: the analysis of class bodies and of assignments (`this[x] = 1`) from the same commit treat a computed key that is not a literal as having no known name. The same omission makes the client compiler silently remove `[x] = 1` from the output when it follows the state field. The test `04-state/field-computed-identifier-key-ok` is an expected failure of the reference implementation.

- [[req:state.field.assignment-in-nested-function]] An assignment to `this.n` inside a function nested in the constructor, before the state field declaration of `n`, MUST NOT cause `state_field_invalid_assignment`.

### Duplicate class members {#sec-state-fields-duplicate-members}

In runes mode the compiler also rejects some duplicate class members, because a state field is compiled to an accessor pair and would otherwise silently conflict with a method or field of the same name. The check is an ordered scan of the class body, followed by a check of the state fields.

#### CheckDuplicateClassMembers ( C ) {#sec-checkduplicateclassmembers}

```algorithm
CheckDuplicateClassMembers(C)
1. Let kinds be a new empty Map from member keys to Lists of Strings. A **member key** is a name, together with whether the member is static and whether it is private.
2. For each element m of the ClassBody of C, in source order, do
   a. If m is a class field (PropertyDefinition) that is not static and not computed, then
      i. If m is a state field declaration f, perform CheckStateFieldMember(kinds, the member key of f).
      ii. Let k be the member key of m.
      iii. If kinds has an entry for k, throw a compile error with code `duplicate_class_field`.
      iv. Add an entry k → « "assigned" » to kinds if m has an initializer, and k → « "field" » otherwise.
   b. Else, if m is a MethodDefinition whose kind is not "constructor" and that is not computed, then
      i. Let k be the member key of m.
      ii. If kinds has no entry for k, add an entry k → « m.kind » and continue with the next element.
      iii. Let list be the entry of k in kinds.
      iv. If list contains m.kind, "field" or "assigned", throw a compile error with code `duplicate_class_field`.
      v. If m.kind is "get" and list is « "set" », or m.kind is "set" and list is « "get" », append m.kind to list and continue with the next element.
      vi. If m.kind is "method", append "method" to list and continue with the next element.
      vii. Throw a compile error with code `duplicate_class_field`.
3. For each state field declaration f in the body of the constructor of C, in source order, perform CheckStateFieldMember(kinds, the member key of f), which is not static.
4. Return unused.
```

```algorithm
CheckStateFieldMember(kinds, k)
1. If kinds has an entry for k whose list is not « "field" », throw a compile error with code `duplicate_class_field`.
2. Return unused.
```

Static class fields and computed members are not considered. Static methods are keyed separately from instance members, and private members separately from other members.

- [[req:state.field.duplicate-member]] It is a compile error with code `duplicate_class_field` if a class in runes mode has a state field and a method, getter, setter or class field with an initializer of the same name (and the same staticness), for example `x = $state(0); x() {}`, or `x = 1;` together with `this.x = $state(0)` in the constructor.
- [[req:state.field.duplicate-member-plain]] It is a compile error with code `duplicate_class_field`, by [[ref:sec-checkduplicateclassmembers]], if a class in runes mode has two non-static, non-computed class fields with the same name; two methods with the same name and staticness; two getters or two setters with the same name; a non-static class field and a method, getter or setter of the same name, in either order; or a getter or setter that follows a method of the same name.
- [[req:state.field.duplicate-member-order]] A method that follows a getter or a setter of the same name (`get x() {} x() {}`) MUST be accepted: the scan only rejects a member whose kind is already recorded, or a getter or setter whose name has a different kind recorded.
- [[req:state.field.duplicate-member-static-fields]] Static class fields are not checked: two static fields with the same name MUST be accepted.
- [[req:state.field.duplicate-member-accessor-pair]] A getter and a setter with the same name, and a static method and an instance method with the same name, MUST NOT cause `duplicate_class_field`.
- [[req:state.field.duplicate-member-distinct-names]] Members that are different properties in ECMAScript MUST NOT cause `duplicate_class_field`, `state_field_duplicate` or `state_field_invalid_assignment`, also when their keys are spelled alike: a private member `#x` and a member `'#x'` (`#x = $state(0); '#x' = $state(1);`, `#x = 1; '#x' = 2;`), and a static method `x` and an instance member `'@x'`.

> NOTE: The reference implementation compares the text of the keys, with `#` before a private name and `@` before a static one, and rejects these classes. This is a defect ([[ref:sec-annex-f-state-field-key-text]]), which sveltejs/svelte#19817 corrected after the pinned version.

- [[req:state.field.predeclared]] A class field without an initializer and with the same name as a state field declared in the constructor (`count;` together with `this.count = $state(0)`) MUST be accepted; it does not create an own property that would hide the state field.
- [[req:state.field.static-same-name]] A static class field MUST NOT conflict with an instance state field of the same name: `static x = 1; x = $state(0);` MUST be accepted.

> NOTE: The reference implementation rejects `static x = 1; x = $state(0);` (and `static x = 1;` together with `this.x = $state(0)` in the constructor) with `state_field_invalid_assignment`: the check that a field initializer does not assign a state field before its declaration (sveltejs/svelte#15820, d103adff9) ignores whether the field is static. A static field is a property of the class constructor, not of instances, so it cannot assign the state field. The same confusion in `duplicate_class_field` was reported as a false positive (sveltejs/svelte#16524) and fixed by sveltejs/svelte#16526 (f5950f866), whose test has a static method and a state field of the same name. When the static field follows the state field, the client compiler silently removes it from the output. The test `04-state/field-static-same-name` is an expected failure of the reference implementation.

## Static semantics: warnings {#sec-state-fields-warnings}

Creating a class (and so its state field accessors) each time a function runs is slow. The compiler warns about class declarations and class expressions that are evaluated repeatedly. The rules of this sub-clause apply to components in either mode and to Svelte modules.

The **function depth** of a node is the number of the following nodes that contain it: the body (a `BlockStatement`) of a function declaration, a function expression (including a method or an accessor) or an arrow function, a class static block, and, in legacy mode, a reactive statement of the instance script (`$: ...`, [[ref:sec-legacy-reactive-declarations]]). An arrow function whose body is an expression does not count. In a component, 1 is added for a node in the instance script or in the template; a node in the module script and a node of a Svelte module get no addition.

- [[req:state.perf.inline-class]] The compiler MUST emit a warning with code `perf_avoid_inline_class` for a `NewExpression` whose callee is a `ClassExpression` (`new class { ... }()`) and whose function depth is greater than 0. In particular, it is emitted for such an expression at the top level of the instance script or in the template, and not for one at the top level of a Svelte module or of a module script.
- [[req:state.perf.nested-class]] The compiler MUST emit a warning with code `perf_avoid_nested_class` for a class declaration whose function depth is greater than 1 in the instance script, in the template or in a Svelte module, or greater than 0 in the module script of a component. A class expression that is not the callee of `new` does not cause it.

> NOTE: The reference implementation visits the content of a reactive statement twice and emits both warnings twice for a class in it. This is a defect (Annex F).

> NOTE: Because the instance script and Svelte modules have different base depths, a class declared in a top-level function of a Svelte module does not cause `perf_avoid_nested_class`, while the same function in the instance script or in the module script of a component does.

## Runtime semantics: client {#sec-state-fields-runtime-client}

For each state field `f` of a class `C` with rune `$state` or `$state.raw`:

1. A source `s` is created when the declaration of `f` is evaluated: for a class field, when the field initializers of the instance run, in field order ([ECMA-262, InitializeInstanceElements](https://tc39.es/ecma262/#sec-initializeinstanceelements)); for a constructor declaration, when the expression statement runs. The value of `s` is the argument of the rune call (or `undefined`), passed through `CreateStateProxy` for `$state`.
2. If `f` is private, a member expression `o.#name` whose private name is the name of `f` (with `this` or any other object `o` of class `C` as its object) reads `Get(s)` for the source `s` of `o`, and assignments and updates to it perform the same operations as for a state variable ([[ref:state.decl.write]]).
3. If `f` is not private, `C.prototype` has an accessor property named by the name of `f`, whose getter returns `Get(s)` for the source `s` of `this`, and whose setter `set(v)` performs `Set(s, CreateStateProxy(v))` for a `$state` field and `Set(s, v)` for a `$state.raw` field.

- [[req:state.field.accessor]] On the client, a non-private state field is an accessor property of the class prototype: it is not an own property of instances, so it is not enumerable on instances (`Object.keys(instance)` and `JSON.stringify(instance)` do not include it), while `name in instance` is true.
- [[req:state.field.reactive]] Reading a state field in a reaction makes the reaction depend on it, and assigning it re-runs those reactions, for public and private fields alike.
- [[req:state.field.proxy]] A plain object or array stored in a `$state` field (initially or by assignment) is a state proxy; a value stored in a `$state.raw` field is stored as is.
- [[req:state.field.logical-assignment]] A logical assignment (`&&=`, `||=`, `??=`) whose target is a state field, public or private, MUST short-circuit as in ECMAScript: when it short-circuits, the right operand is not evaluated and no write of the field is performed (so [[ref:sec-checkmutation]] is not performed, and the assignment does not throw `state_unsafe_mutation` inside a derived); otherwise the field is assigned as by an assignment with the operator `=`, and the value of the expression is as specified by [[ref:state.field.assignment-value]].

> NOTE: This differs from a logical assignment to a state variable, which always performs a write ([[ref:state.decl.logical-assignment]]). For a public field the assignment is an ordinary ECMAScript logical assignment to the accessor property. For private fields the reference implementation compiled the short-circuit away in some versions; sveltejs/svelte#18594 (384ee73aa, "preserve logical assignments to private state fields") restored the ECMAScript behavior, with a test that reads the fields in a derived.

- [[req:state.field.assignment-value]] The value of an assignment expression with the operator `=`, or of a logical assignment that does not short-circuit, whose target is a state field is: for a private state field, the value stored in its source, as for a state variable ([[ref:state.decl.assignment-value]]), so on the client `(this.#a = o)` and `(this.#a ||= o)` with a plain object `o` evaluate to the state proxy of `o`, not to `o`; for a public state field, the right operand, as for any ECMAScript assignment to an accessor property.

- [[req:state.field.private-receiver]] A private state field accessed on another instance of the class (`other.#count++` in a method) MUST read and write that instance's source, reactively, in methods and in the constructor alike. When the member expression `o.#name` is the callee of a call or the tag of a tagged template, `o` is the `this` value of the call, as in ECMA-262. A public state field and a private state field whose names differ only by the `#` (`count` and `#count`) are distinct fields with distinct sources.
> NOTE: In a constructor, the reference client reads a private `$state` or `$state.raw` field of another instance without tracking it. This is a defect ([[ref:sec-annex-f-state-field-constructor-receiver]]); the test `04-state/field-private-other-instance-constructor` is an expected failure. The reference also calls a function held by a private state field without its object as `this` ([[ref:sec-annex-f-private-field-call-receiver]]).

- [[req:state.field.per-instance]] Each instance has its own sources: assigning a state field of one instance does not affect another instance.
- [[req:state.field.subclass]] State fields declared by a base class and by a subclass both work on instances of the subclass, including state fields declared in the subclass constructor after `super()`.
- [[req:state.field.this-binding]] The accessors and methods are ordinary class members: a method passed as a callback without its receiver (for example `onclick={obj.method}`) is called with another `this`, while an arrow function stored in a class field keeps the instance as `this`.

Reading a state field declared in the constructor before its declaration has executed is implementation-defined ([[ref:sec-annex-e-04-state]]).

## Runtime semantics: server {#sec-state-fields-runtime-server}

- [[req:state.field.server]] On the server, reading and assigning a `$state` or `$state.raw` field of an instance yields the values assigned, as for an ordinary property, and the rendered HTML shows the value at the time the template expression is evaluated.

Whether a state field is an own data property of instances or an accessor on the prototype on the server is implementation-defined ([[ref:sec-annex-e-04-state]]); the reference implementation compiles `$state` and `$state.raw` fields to ordinary class fields on the server.
