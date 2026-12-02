/-
  Annex D.3 (SvelteCore): JavaScript fragments.

  JavaScript and TypeScript are not formalized. A piece of JavaScript in the abstract syntax is a
  `Js` fragment: the text matched by an external nonterminal (or a part of such a match that the
  JS oracle reports), with its span. Everything the specification asks about the inside of a
  fragment is answered by the oracles of `SvelteCore/Oracle.lean`, which are parameters of the
  models, never axioms. The types of this file are the vocabulary of those answers.
  See spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Source

namespace SvelteCore

/-- The external nonterminals of the grammar (sec-external-nonterminals): `@Expression`
    (sec-external-expression), `@EachBlockExpression` (sec-external-each-block-expression),
    `@Pattern` (sec-external-pattern), `@SnippetParameters` (sec-external-snippet-parameters),
    `@LexicalDeclaration` (sec-external-lexical-declaration), `@Program`
    (sec-external-program), `@StyleSheet` (sec-external-style-sheet), and `@UnicodeIDStart`,
    `@UnicodeIDContinue`, `@UnicodeUppercaseLetter` (sec-external-unicode). -/
inductive External where
  | expression
  | eachBlockExpression
  | pattern
  | snippetParameters
  | lexicalDeclaration
  | program
  | styleSheet
  | unicodeIDStart
  | unicodeIDContinue
  | unicodeUppercaseLetter
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- What a JavaScript fragment is, syntactically: an ECMAScript `Expression` (the matches of
    `@Expression` and `@EachBlockExpression`, sec-external-expression,
    sec-external-each-block-expression, and the sub-expressions that the oracle reports), a
    binding pattern with an optional type annotation and an optional initializer (`@Pattern`,
    sec-external-pattern, and the binding elements of a parameter list), a formal parameter list
    (`@SnippetParameters`, sec-external-snippet-parameters), a `let` or `const` declaration
    (`@LexicalDeclaration`, sec-external-lexical-declaration), a statement or declaration of a
    script (sec-script-content), or a whole *Module* (`@Program`, sec-external-program). -/
inductive JsKind where
  | expression
  | pattern
  | parameters
  | declaration
  | statement
  | program
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A JavaScript fragment: its kind, its span in the source text, and its text (the text of the
    span; kept so that an oracle can answer without the source text). The parentheses that
    enclose an expression are part of it (sec-external-nonterminals-parse-expression: "with
    parentheses retained"). -/
structure Js where
  kind : JsKind
  span : Span
  text : String
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An ECMAScript literal (ECMA-262 `Literal` and `RegularExpressionLiteral`), as needed by
    StaticOptionValue step 7 (sec-staticoptionvalue) and ReadCustomElementOption
    (sec-readcustomelementoption). A number or BigInt is kept as its source text. -/
inductive JsLiteral where
  | string (value : String)
  | number (text : String)
  | bigint (text : String)
  | boolean (value : Bool)
  | null
  | regexp (text : String)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The key of a property definition of an object literal, or the property of a member
    expression (ECMA-262 `PropertyName`, `MemberExpression`): an identifier name, a string or
    number literal key, a private name `#x`, or a computed key `[e]` (GetRuneName steps 3.a,
    sec-getrunename; ReadCustomElementOption step 7, sec-readcustomelementoption). -/
inductive JsKey where
  | name (name : String)
  | literal (lit : JsLiteral)
  | privateName (name : String)
  | computed (expr : Js)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The form of a property definition of an object literal (ECMA-262 `PropertyDefinition`):
    `key: value`, a shorthand `{ x }`, a method, a getter, a setter, or a spread `...e`
    (ReadCustomElementOption step 7, sec-readcustomelementoption). -/
inductive JsPropertyForm where
  | init
  | shorthand
  | method
  | getter
  | setter
  | spread
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A property definition of an object literal; for a spread, `key` is irrelevant and `value`
    is the spread argument (sec-readcustomelementoption). -/
structure JsProperty where
  form : JsPropertyForm
  key : JsKey
  value : Js
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The outermost syntactic form of an expression fragment, one level deep. The sub-fragments are
    again `Js` fragments, so that the static semantics can walk an expression as far as it needs
    to: GetRuneName (sec-getrunename) walks member and call expressions; the attribute rules ask
    whether an expression is an unparenthesized sequence expression (attr.sequence-expression,
    sec-attributes-early-errors); the debug tag takes the operands of a sequence
    (sec-debug-tag-syntax); the render tag needs the call, its callee and its arguments
    (sec-render-tag-syntax); `bind:` needs identifiers, member expressions and getter/setter
    pairs after the TypeScript wrappers are erased (sec-bind-directive-syntax,
    sec-typescript-erasure); StaticOptionValue needs literals (sec-staticoptionvalue);
    ReadCustomElementOption needs object literals (sec-readcustomelementoption).

    `paren e` is a parenthesized expression `(e)`; `tsWrapper e` is a TypeScript-only wrapper
    around `e` (`e as T`, `e satisfies T`, `e!`, `<T>e`, an instantiation expression `e<T>`),
    which TypeScript erasure removes (sec-typescript-erasure). `member` and `call` carry whether
    the member access or call is optional (`?.`); `optionalChain e` is the `ChainExpression`
    that wraps an optional chain (sec-getrunename, sec-render-tag-syntax). An element of
    `call` arguments or of an array literal may be `spread e`. -/
inductive ExprShape where
  | identifier (name : String)
  | literal (lit : JsLiteral)
  | templateLiteral (quasis : List String) (exprs : List Js)
  | paren (expr : Js)
  | tsWrapper (expr : Js)
  | sequence (operands : List Js)
  | member (object : Js) (property : JsKey) (optional : Bool)
  | call (callee : Js) (args : List Js) (optional : Bool)
  | optionalChain (expr : Js)
  | spread (arg : Js)
  | function (arrow : Bool) (async : Bool)
  | object (properties : List JsProperty)
  | array (elements : List (Option Js))
  | assignment (operator : String) (target : Js) (value : Js)
  | await (arg : Js)
  | other
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The form of a declaration that a fragment contains (the **declaration form** of a binding,
    sec-scopes): `var`, `let`, `const`, a function declaration, a class declaration, an import
    (named, default or namespace), a type-only import (exempt from CheckDeclaredName step 2,
    sec-checkdeclaredname), a parameter of a function, method or arrow function (including the
    identifiers of a destructuring parameter and of a rest parameter, CheckDeclaredName step 1),
    a `catch` parameter, the name of a named function expression, and the name of a named class
    expression (sec-scope-tree item 6, scope.class-expression). The suffix `_` avoids Lean
    keywords. -/
inductive DeclForm where
  | var_
  | let_
  | const_
  | function_
  | class_
  | import_
  | typeImport
  | parameter
  | catchParameter
  | functionName
  | className
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A binding declared inside a fragment, as ECMA-262 scope analysis gives it
    (sec-scope-tree item 4): its name and span, its declaration form, and its depth: the number of
    function bodies of the fragment (of function declarations, function expressions, methods,
    getters, setters, arrow functions and class static blocks) that enclose its declaring scope.
    FunctionDepth (sec-functiondepth) of the declaring scope is the depth of the fragment's own
    scope plus this number; the parameters of a function are not inside its body (they have the
    depth of the function itself, NOTE of sec-functiondepth). -/
structure JsBinding where
  name : String
  span : Span
  form : DeclForm
  depth : Nat
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- How a reference is used (sec-assignments): read only; the whole target, or a name of
    AssignedNames of the target (sec-assignednames), of an assignment with `=`; the target of a
    compound or logical assignment or of an update expression (`+=`, `??=`, `++`), which also
    reads it; or the object at the root of a member expression that is an assignment target
    (`a.b = c`, `a[i]++`), which mutates the object without assigning the binding. -/
inductive RefRole where
  | read
  | assign
  | update
  | mutate
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A free reference of a fragment: an identifier in a reference position
    (sec-identifier-resolution) that does not resolve to a binding declared inside the fragment
    (ECMA-262 scope analysis within the fragment is the oracle's; resolution against the scopes
    of the component, ResolveBinding, sec-resolvebinding, is the model's). `depth` is the number
    of function bodies of the fragment that enclose it, counted as for `JsBinding.depth`;
    `inNonArrowFunction` is whether one of them belongs to a function that is not an arrow
    function (scope.arguments, sec-scopes-early-errors). -/
structure JsReference where
  name : String
  span : Span
  role : RefRole
  depth : Nat
  inNonArrowFunction : Bool
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteCore
