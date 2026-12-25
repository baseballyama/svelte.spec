---
id: sec-assignments
title: Assignments
---

This clause restricts the targets of assignments, in the scripts and in the template of a component, and in a module (`.svelte.js`). An **assignment** is an *AssignmentExpression* with any assignment operator (`=`, compound operators such as `+=`, and logical assignment operators such as `??=`), an *UpdateExpression* (`++`, `--`), or a `bind:` directive whose expression is not a getter/setter pair ([[ref:sec-bind-directive]]). The assignments of a `for-in` or `for-of` head are also assignments.

The **assigned names** of an assignment target are computed as follows:

### AssignedNames ( target ) {#sec-assignednames}

```algorithm
AssignedNames(target)
1. If target is an identifier reference, return « target ».
2. If target is a TypeScript `as` expression, `satisfies` expression, non-null assertion (`x!`) or angle-bracket type assertion (`<T>x`), return AssignedNames(its operand) ([[ref:ts.erase.static]]).
3. If target is an array pattern (or array literal used as a destructuring target), return the list-concatenation of AssignedNames(e) for every element e that is not an elision.
4. If target is an object pattern (or object literal used as a destructuring target), return the list-concatenation of AssignedNames(v) for the value v of every property, and AssignedNames(r) for a rest element r.
5. If target is a rest element, return AssignedNames of its argument.
6. If target is a destructuring default (`t = default`), return AssignedNames(t).
7. Return a new empty List.
```

A member expression target (`a.b = c`, `a[i]++`) has no assigned names: it mutates an object and never reassigns a binding.

## Static semantics: early errors {#sec-assignments-early-errors}

For each assignment, let *names* be AssignedNames of its target (of its expression, for `bind:`). For each identifier *id* in *names*, let *b* be ResolveBinding(*id*, the scope of the assignment).

- [[req:scope.assign.const]] It is an early error with code `constant_assignment` if *b* is declared by `const` (in a script, a declaration tag or a `{@const}` tag), is an each block index, is the value of a `{:then}` or the error of a `{:catch}` clause, or is declared by a `let:` directive, and the assignment is not a `bind:` directive. The identifiers and the statement heads that [[ref:scope.assign.patterns]] leaves out are excepted: for them, the error is implementation-defined.
- [[req:scope.assign.import]] It is an early error with code `constant_assignment` if *b* is declared by an import declaration (named, default or namespace import) and the assignment is not a `bind:` directive, with the same exceptions as [[ref:scope.assign.const]].
- [[req:scope.assign.binding-const]] It is an early error with code `constant_binding` if the assignment is a `bind:` directive (including `bind:this`) and *b* is a binding that [[ref:scope.assign.const]] or [[ref:scope.assign.import]] describes.
- [[req:scope.assign.each-item]] In runes mode, it is an early error with code `each_item_invalid_assignment` if *b* is declared by the context pattern of an each block. In legacy mode such an assignment is permitted ([[ref:sec-legacy-each-item-assignment]]).
- [[req:scope.assign.snippet-param]] It is an early error with code `snippet_parameter_assignment` if *b* is declared by a parameter of a snippet block, in either mode.
- [[req:scope.assign.props-id]] In runes mode, it is an early error with code `constant_assignment` if *b* is the binding declared by `$props.id()` ([[ref:sec-props-id]]) with `let` or `var`, including when the assignment is a `bind:` directive. When that binding is declared with `const`, [[ref:scope.assign.const]] and [[ref:scope.assign.binding-const]] apply instead, so a `bind:` directive is an error with code `constant_binding`.
- [[req:scope.assign.patterns]] The checks of [[ref:scope.assign.const]], [[ref:scope.assign.import]] and [[ref:scope.assign.binding-const]] MUST be applied to a target that is an identifier, to every element of an array pattern and to the value of every property of an object pattern, recursively; they are not required for an identifier that occurs only inside a rest element or a destructuring default, nor for the head of a `for-in` or `for-of` statement. The checks of [[ref:scope.assign.each-item]] and [[ref:scope.assign.snippet-param]] MUST be applied to every name in AssignedNames, including names inside rest elements, destructuring defaults and nested patterns, and to the heads of `for-in` and `for-of` statements.

For a `const` or import binding whose name occurs in AssignedNames only inside a rest element or a destructuring default, or in the head of a `for-in` or `for-of` statement, the compiler MAY reject the assignment with code `constant_assignment`. If it does not, the assignment behaves as ECMA-262 specifies: it throws a `TypeError` when it is evaluated. Which of the two happens is implementation-defined.

> NOTE: The reference implementation applies [[ref:scope.assign.each-item]], [[ref:scope.assign.snippet-param]] and [[ref:scope.assign.props-id]] only when the whole target is an identifier (after the TypeScript wrappers of AssignedNames step 2 are removed), and applies none of the checks of this clause to the heads of `for-in` and `for-of` statements (`validate_assignment` in `2-analyze/visitors/shared/utils.js`; its helper `validate_no_const_assignment` does descend into patterns). A destructuring assignment to an each item then writes to the collection as in legacy mode, although the documentation of `each_item_invalid_assignment` states that reassigning the each block argument "is forbidden in runes mode" because it "turned out to be buggy and unpredictable". One to a snippet parameter produces `[p()] = [2]`, which fails to load, and a `for-of` or `for-in` head produces `for ($.get(item) of ...)` or `for (p() in ...)`, which throws when it runs. One to the `$props.id()` binding declared with `let` (`[id] = ['x']`) is accepted, and throws a `TypeError` when it runs because the binding is emitted as `const`; sveltejs/svelte#15185 (commit 85f83ec43) added the check for plain assignments. These are defects of the reference implementation.

- [[req:scope.assign.allowed]] Assignments to bindings declared by `let`, `var`, function and class declarations, snippet names, and global references, and assignments whose target is a member expression (including a member of a constant, an import, an each item or a snippet parameter), MUST NOT be rejected by this clause.
- [[req:scope.assign.invalid-target]] An assignment target that is not a valid ECMAScript *LeftHandSideExpression* for the operator (for example `f() = 1` or `1++`) is an early error of ECMA-262 and MUST be rejected with code `js_parse_error`.

> NOTE: The reference implementation analyzes only the body of an arrow function that is the getter or the setter of a `bind:` directive, in the scope of the element. With an expression as the body, an assignment to a parameter is therefore checked against an outer binding of the same name (`const a = 1` and `bind:value={() => b, (a) => (a = 1)}` give `constant_assignment`), and the default values of the parameters are not checked at all. This is a defect (Annex F).

> NOTE: Assignments to a store subscription `$name` are defined by [[ref:sec-store-subscription-assignment]]. Assignments to `$state`, `$derived` and prop bindings are defined by [[ref:sec-state]], [[ref:sec-derived]] and [[ref:sec-props-rune]].

## Runtime semantics {#sec-assignments-runtime}

- [[req:scope.assign.template-runtime]] An assignment in a template expression MUST assign the binding denoted by its target, with the same effect as the same assignment in the instance script.
