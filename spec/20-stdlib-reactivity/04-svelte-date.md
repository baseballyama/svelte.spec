---
id: sec-sveltedate
title: SvelteDate
---

`SvelteDate` is a subclass of `Date` ([ECMA-262 Date objects](https://tc39.es/ecma262/#sec-date-objects)). In the client variant, an instance has the internal slot of a `Date` ([[DateValue]]) and the following ones:

| Slot | Value |
|---|---|
| [[TimeSource]] | a source holding the time value of the date |
| [[MethodDeriveds]] | a mapping from method names to deriveds |
| [[CreationRun]] | the reaction run that created the instance, or none ([[ref:sec-createinstancesource]]) |

In the server variant, `SvelteDate` behaves as `Date` ([[ref:lib.reactivity.variants.server-builtins]]).

## SvelteDate ( ...values ) {#sec-sveltedate-constructor}

```algorithm
SvelteDate(...values)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let date be ? Construct(%Date%, values, NewTarget).
3. Set date.[[TimeSource]] to CreateSource(date.[[DateValue]]).
4. Set date.[[MethodDeriveds]] to a new empty mapping.
5. Set date.[[CreationRun]] to the current run, or to none if there is none.
6. Return date.
```

- [[req:lib.reactivity.date.constructor]] `new SvelteDate(...values)` MUST accept the same arguments as `new Date(...values)` and create a date with the same time value.

## Reading methods {#sec-sveltedate-reading}

The **reading methods** of `Date.prototype` are its own properties whose name is a String that starts with `"get"` or `"to"`, and the property `"valueOf"`. The **writing methods** are its own properties whose name is a String that starts with `"set"`. Which properties these are depends on the host (for example `getYear`, `setYear` and `toGMTString` of [ECMA-262 Annex B](https://tc39.es/ecma262/#sec-additional-properties-of-the-date.prototype-object)). After the first `SvelteDate` has been constructed, `SvelteDate.prototype` has an own method for every reading and every writing method, with the same name ([[ref:sec-sveltedate-lazy-methods]]).

For a reading method named *name*, `SvelteDate.prototype[name]` performs the following steps when called with arguments *args*:

```algorithm
1. Let date be the this value.
2. Perform ? RequireInternalSlot(date, [[TimeSource]]).
3. Let native be %Date.prototype%[name].
4. If args is not empty, then
   a. Perform Get(date.[[TimeSource]]).
   b. Return ? Call(native, date, args).
5. If date.[[MethodDeriveds]] has no entry for name, then
   a. Let fn be a new function with no parameters that performs:
      i. Perform Get(date.[[TimeSource]]).
      ii. Return ? Call(native, date, « »).
   b. Let d be CreateDerived(fn), except that d.[[Owner]] is null, and that instead of step 3 of CreateDerived, if
      date.[[CreationRun]] is not none and is in progress, and experimental async mode is off, d is appended to the owned sources of that run.
   c. Add name → d to date.[[MethodDeriveds]].
6. Return ? Get(the entry of date.[[MethodDeriveds]] for name).
```

The derived of step 5 is shared by all readers. It has no owner, so it does not go inert ([[ref:reactivity.derived.inert]]) when the effect in which the method was first called is destroyed. Like the sources of [[ref:sec-createinstancesource]], it is local state only of the run that created the instance: any other reaction that calls the method first depends on it. Because a derived only notifies its readers when its value changes (StrictEquals), a reaction that calls a reading method without arguments re-runs only when the result of that method changes. The result is compared when the shared derived is evaluated: when the method is next called without arguments, by any code, inside or outside a reaction, or when a reaction that called it is checked ([[ref:sec-isdirty]]). A **change** of the result is an evaluation whose result is not IsStrictlyEqual to the result of the evaluation before it. Writes whose net effect leaves the result unchanged therefore re-run a reaction only if the method was called in between: an effect that read `getUTCHours()` (10) does not re-run after `setUTCHours(11)` and `setUTCHours(10)`, but does if `getUTCHours()` was called, even outside any reaction, between the two writes.

- [[req:lib.reactivity.date.getter]] A reaction that called a reading method without arguments (for example `getHours()`) MUST re-run when the result of that method changes after its call (a change as defined above).
- [[req:lib.reactivity.date.getter-isolated]] A reaction that only called reading methods without arguments MUST NOT re-run when writes change the time value but none of the results it read changes after its calls (for example `getHours()` after `setMinutes`, within the same hour).
- [[req:lib.reactivity.date.getter-read-between]] When the writes made after a reaction called a reading method without arguments leave its result unchanged, the reaction MUST re-run if the method was called between the writes while its result differed (the call, also outside any reaction, records a change), and MUST NOT re-run otherwise.
- [[req:lib.reactivity.date.getter-args]] A reaction that called a reading method with one or more arguments (for example `toLocaleDateString('en-US')`) MUST re-run whenever the time value changes.
- [[req:lib.reactivity.date.coercion]] Converting a `SvelteDate` to a primitive (`+date`, `` `${date}` ``, `date + ''`) MUST be a reactive read, because `Date.prototype[@@toPrimitive]` calls the `valueOf` or `toString` method of the instance.
- [[req:lib.reactivity.date.shared]] The results of reading methods MUST be consistent between readers: a derived that first called a reading method, and other reactions that call it later, MUST all observe later writes, also after the reaction that first called the method has been destroyed. This does not apply to the run that created the instance, which does not depend on it ([[ref:sec-createinstancesource]]).

> NOTE: The reference implementation creates the derived with the reaction that created the instance as active reaction, but with the effect of the first caller as owner. So all readers stop updating when that effect is destroyed ([[ref:sec-annex-f-date-first-reader-destroyed]]), and the first reader of a date created in a derived, or in an effect that is still running, does not update ([[ref:sec-annex-f-date-created-in-derived]]).

## Writing methods {#sec-sveltedate-writing}

For a writing method named *name*, `SvelteDate.prototype[name]` performs the following steps when called with arguments *args*:

```algorithm
1. Let date be the this value.
2. Perform ? RequireInternalSlot(date, [[TimeSource]]).
3. Perform ? CheckMutation(date.[[TimeSource]]).
4. Let result be ? Call(%Date.prototype%[name], date, args).
5. Perform InternalSet(date.[[TimeSource]], date.[[DateValue]]).
6. Return result.
```

- [[req:lib.reactivity.date.setter-returns]] A writing method MUST return what the built-in method returns (the new time value).
- [[req:lib.reactivity.date.setter-same]] A writing method that leaves a time value IsStrictlyEqual to the previous one MUST NOT re-run any reaction. A time value NaN is not IsStrictlyEqual to NaN, so a write that leaves a date invalid is a change ([[ref:lib.reactivity.date.invalid]]).
- [[req:lib.reactivity.date.invalid]] Because time values are compared with IsStrictlyEqual, a write that leaves an invalid date invalid (time value NaN) is a change: the reactions that called `getTime()`, `valueOf()` or another reading method whose result is `NaN` re-run, while those whose result is unchanged (for example `toString()`, which returns `"Invalid Date"`) do not.

## Installation of the methods {#sec-sveltedate-lazy-methods}

The methods of [[ref:sec-sveltedate-reading]] and [[ref:sec-sveltedate-writing]] are installed on `SvelteDate.prototype` by the first call of the `SvelteDate` constructor, which enumerates the own property names of the host's `Date.prototype` at that time. Whether they are own properties of `SvelteDate.prototype` before the first `SvelteDate` is constructed, and whether a method added to `Date.prototype` after that enumeration is overridden, are implementation-defined. Before the first construction, an object created with `SvelteDate.prototype` as its prototype without running the constructor (for example with `Reflect.construct(Date, args, SvelteDate)`) uses the methods of `Date.prototype`; after it, calling a reading method on such an object throws a `TypeError` (step 2).

- [[req:lib.reactivity.date.methods-installed]] In the client variant, after a `SvelteDate` has been constructed, `SvelteDate.prototype` MUST have an own property for each reading and each writing method of `Date.prototype`, which is not the method of `Date.prototype`.
- [[req:lib.reactivity.date.other-properties]] `SvelteDate.prototype.constructor` MUST be `SvelteDate` (so the `constructor` of an instance is `SvelteDate`), and `SvelteDate.prototype[@@toPrimitive]` MUST be the method of `Date.prototype`. Whether `SvelteDate.prototype` has other own properties besides `constructor` and the overrides of [[ref:lib.reactivity.date.methods-installed]] is implementation-defined.
