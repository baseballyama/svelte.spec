---
id: sec-state-fields
title: State fields of classes
---

Class instances are never turned into state proxies ([[ref:sec-createstateproxy]]). Instead, a class declares reactive properties with **state fields**. This clause applies to classes in components in runes mode and in Svelte modules; it applies equally to class declarations and class expressions.

## Static semantics: state field declarations {#sec-state-field-declarations}

A **state field declaration** of a class `C` is one of:

1. a class field of `C` (a `PropertyDefinition`) that is not static and not computed, whose value is a rune call of a state creation rune; its key is an identifier, a private identifier, a string literal or a numeric literal;
2. an expression statement of the body of the constructor of `C` (not nested in a block or a function) whose expression is an assignment with operator `=`, whose left operand is `this.name`, `this.#name` or `this[literal]`, and whose right operand is a rune call of a state creation rune.

The **name** of a state field is the identifier name, the private name including its `#`, the string value of the literal, or the numeric literal converted to a String. A state field is **private** if its name starts with `#`. The **rune** of a state field is the rune of its rune call; this clause specifies `$state` and `$state.raw` fields, and [[ref:sec-derived]] specifies `$derived` and `$derived.by` fields.

- [[req:state.field.forms]] Each of the following MUST be accepted as a state field declaration: `x = $state(v)`, `#x = $state(v)`, `'aria-pressed' = $state(v)`, `0 = $state(v)`, and, in the constructor, `this.x = $state(v)`, `this.#x = $state(v)` (where `#x` is declared by the class) and `this['x'] = $state(v)`.
- [[req:state.field.constructor-position]] A state field declaration in the constructor need not be the first statement of the constructor body; it may follow `super(...)` and other statements.

The placement of the rune call itself is checked by [[ref:sec-isvalidstateruneplacement]]:

- [[req:state.field.invalid-static]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the value of a static class field.
- [[req:state.field.invalid-computed]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the value of a computed class field (`['x'] = $state(0)`), or the right operand of an assignment to a computed member of `this` whose property is not a literal (`this[key] = $state(0)`).
- [[req:state.field.invalid-nested]] It is a compile error with code `state_invalid_placement` if an assignment `this.x = $state(...)` is inside a block, a nested function or a method other than the constructor.
- [[req:state.field.invalid-operator]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the right operand of a compound assignment (`this.x += $state(0)`), of an assignment to a member of an object other than `this`, or of an assignment that is itself the right operand of another assignment (`this.y = this.x = $state(0)`).

## Static semantics: early errors {#sec-state-fields-early-errors}

- [[req:state.field.duplicate]] It is a compile error with code `state_field_duplicate` if a class has two state field declarations with the same name, whether in the class body, in the constructor, or one in each.
- [[req:state.field.invalid-assignment]] It is a compile error with code `state_field_invalid_assignment` if the constructor of a class contains, before (in source order) the constructor's state field declaration of name `n`, an assignment or update expression whose target is `this.n` (or `this[literal]` with the same name), and that expression is not inside a nested function. Reading the field before its declaration is not an error.
- [[req:state.field.assignment-in-nested-function]] An assignment to `this.n` inside a function nested in the constructor, before the state field declaration of `n`, MUST NOT cause `state_field_invalid_assignment`.

### Duplicate class members {#sec-state-fields-duplicate-members}

In runes mode the compiler also rejects duplicate class members, because a state field is compiled to an accessor pair and would otherwise silently conflict with a method or field of the same name. Members are compared by name; static members are compared only with static members, and only methods (not fields) are considered among static members.

- [[req:state.field.duplicate-member]] It is a compile error with code `duplicate_class_field` if a class in runes mode has a state field and a method, getter, setter or class field with an initializer of the same name (and the same staticness), for example `x = $state(0); x() {}`, or `x = 1;` together with `this.x = $state(0)` in the constructor.
- [[req:state.field.duplicate-member-plain]] It is a compile error with code `duplicate_class_field` if a class in runes mode has two non-static class fields with the same name, two methods of the same kind with the same name, two getters or two setters with the same name, or a method and a non-static field with the same name.
- [[req:state.field.duplicate-member-accessor-pair]] A getter and a setter with the same name, and a static method and an instance method with the same name, MUST NOT cause `duplicate_class_field`.
- [[req:state.field.predeclared]] A class field without an initializer and with the same name as a state field declared in the constructor (`count;` together with `this.count = $state(0)`) MUST be accepted; it does not create an own property that would hide the state field.
- [[req:state.field.static-same-name]] A static class field MUST NOT conflict with an instance state field of the same name: `static x = 1; x = $state(0);` MUST be accepted.

> NOTE: The reference implementation rejects `static x = 1; x = $state(0);` (and `static x = 1;` together with `this.x = $state(0)` in the constructor) with `state_field_invalid_assignment`: the check that a field initializer does not assign a state field before its declaration ignores whether the field is static. A static field is a property of the class constructor, not of instances, so it cannot assign the state field. The test `04-state/field-static-same-name` is an expected failure of the reference implementation.

## Runtime semantics: client {#sec-state-fields-runtime-client}

For each state field `f` of a class `C` with rune `$state` or `$state.raw`:

1. A source `s` is created when the declaration of `f` is evaluated: for a class field, when the field initializers of the instance run, in field order ([ECMA-262, InitializeInstanceElements](https://tc39.es/ecma262/#sec-initializeinstanceelements)); for a constructor declaration, when the expression statement runs. The value of `s` is the argument of the rune call (or `undefined`), passed through `CreateStateProxy` for `$state`.
2. If `f` is private, `this.#name` reads `Get(s)` and assignments to it perform the same operations as an assignment to a state variable ([[ref:state.decl.write]]).
3. If `f` is not private, `C.prototype` has an accessor property named by the name of `f`, whose getter returns `Get(s)` for the source `s` of `this`, and whose setter `set(v)` performs `Set(s, CreateStateProxy(v))` for a `$state` field and `Set(s, v)` for a `$state.raw` field.

- [[req:state.field.accessor]] On the client, a non-private state field is an accessor property of the class prototype: it is not an own property of instances, so it is not enumerable on instances (`Object.keys(instance)` and `JSON.stringify(instance)` do not include it), while `name in instance` is true.
- [[req:state.field.reactive]] Reading a state field in a reaction makes the reaction depend on it, and assigning it re-runs those reactions, for public and private fields alike.
- [[req:state.field.proxy]] A plain object or array stored in a `$state` field (initially or by assignment) is a state proxy; a value stored in a `$state.raw` field is stored as is.
- [[req:state.field.per-instance]] Each instance has its own sources: assigning a state field of one instance does not affect another instance.
- [[req:state.field.subclass]] State fields declared by a base class and by a subclass both work on instances of the subclass, including state fields declared in the subclass constructor after `super()`.
- [[req:state.field.this-binding]] The accessors and methods are ordinary class members: a method passed as a callback without its receiver (for example `onclick={obj.method}`) is called with another `this`, while an arrow function stored in a class field keeps the instance as `this`.

Reading a state field declared in the constructor before its declaration has executed is implementation-defined ([[ref:sec-annex-e-04-state]]).

## Runtime semantics: server {#sec-state-fields-runtime-server}

- [[req:state.field.server]] On the server, reading and assigning a `$state` or `$state.raw` field of an instance yields the values assigned, as for an ordinary property, and the rendered HTML shows the value at the time the template expression is evaluated.

Whether a state field is an own data property of instances or an accessor on the prototype on the server is implementation-defined ([[ref:sec-annex-e-04-state]]); the reference implementation compiles `$state` and `$state.raw` fields to ordinary class fields on the server.
