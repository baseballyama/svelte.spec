# Grammar tooling

These tools check the grammar in `spec/` by machine. They collect every
normative `grammar` block (notation: CONTRIBUTING.md section 5), check that the
combined grammar is a well-formed PEG, and run it as a parser against the
reference parser (`svelte/compiler` at the pinned version) on about 5,000
`.svelte` files.

## Running

```sh
pnpm test:grammar                         # = node grammar/check.js
node grammar/check.js --spec-dir=grammar/fixtures/mini/spec   # run on the test fixture
node grammar/check.js --allow-incomplete  # undefined/unreachable nonterminals become warnings
node grammar/check.js --skip-diff         # well-formedness only
node grammar/check.js --filter=parser-modern   # restrict the corpus by path substring
node grammar/check.js --print-grammar     # print the combined grammar with source locations
node grammar/test-externals.js            # self-test of the external nonterminals
node grammar/extract.js [specDir]         # print the extracted productions
```

`check.js` exits non-zero on any error: a syntax error in a block, a
well-formedness error, or a differential mismatch. Behavior while the spec is
being written:

- no grammar blocks: passes with a message;
- grammar blocks but no `Component` yet: only the per-production checks run.
  Undefined nonterminals are still errors; use `--allow-incomplete` during
  drafting;
- `Component` defined: every check plus the differential test.

The differential test writes a JSON report to `grammar/.report.json`
(gitignored), with a summary, mismatch categories with examples, every
mismatching file, and the slowest files. The console shows the largest
categories (`--categories=N`, `--examples=N`).

The reference corpus comes from a checkout of sveltejs/svelte at the pinned
version. The default location is `../svelte` next to this repository; override
it with `--reference-repo=DIR` or `SVELTE_REPO`. The corpus is every git-tracked
`.svelte` file under `packages/svelte/tests/**/samples/**`, plus every
`.svelte` file under `tests/suite/` of this repository.

## Debugging a production: `--try`

```sh
node grammar/check.js --try=Fragment '<div class="a {b}">{x}</div>'
node grammar/check.js --try=EachBlock --file=some.svelte --ts
node grammar/check.js --try=Component --file=App.svelte --preprocess --depth=3
```

On success `--try` prints the parse tree. Each node shows its nonterminal,
`[start,end)` in UTF-16 offsets, and the matched text. On failure it prints the
**furthest failure position**, with a caret under the source line, the set of
terminals, lookaheads and externals expected there (including the reason an
external failed, such as acorn's message), and the stack of nonterminals being
matched at that point. This is usually enough to find the faulty production.

Options: `--ts` / `--js` force the [TS] parameter (by default it is detected
from the input, as for a component). `--prefix` accepts a match that does not
consume the whole input. `--preprocess` applies the BOM/trailing white space
preprocessing used for `Component`. `--depth=N` limits the printed tree depth.
Other flags combine with `--spec-dir`.

## Architecture

| File | Role |
|---|---|
| `extract.js` | Finds `grammar` fences in `spec/**/*.md` (sorted, deterministic). Skips a block when the closest non-blank line before it is `<!-- grammar: informative -->`. Records file and line. |
| `parse-notation.js` | Parses the notation into an AST (`choice`, `seq`, `opt`/`star`/`plus`, `and`/`not`, `ref`, `ext`, `lit` (with `ci` for `i"..."`), `class`, `any`, `capture` for `$name:e`, `backref` for `$=name`). `$name:` is a prefix operator like `&`/`!`, so `$x:e*` captures `e*`. Errors carry `file:line:column`. Also `show(expr)`. |
| `wellformed.js` | Checks the grammar: duplicate definitions, undefined nonterminals, unknown externals, PascalCase names (`_`/`__` exempt), helper prefix rule (warning), nullability, repetition of a nullable expression (`e*` where `e` can match empty would loop forever), left recursion (direct and indirect, through nullable prefixes and lookaheads), reachability from `Component`, and captures (below). |
| `peg.js` | Packrat PEG interpreter over code points. Each production compiles to a closure and is memoized per position (and per capture environment, see below). Externals are memoized per position. Records the furthest failure. Builds a parse tree of nonterminal matches. Nonterminals whose name starts with `_` are hidden from the tree. |
| `externals.js` | External nonterminals (`@Expression`, `@EachBlockExpression`, `@Pattern`, `@SnippetParameters`, `@LexicalDeclaration`, `@Program`, `@StyleSheet`, `@UnicodeIDStart`, `@UnicodeIDContinue`, `@UnicodeUppercaseLetter`), the [TS] parameter, and source preprocessing. Each one mirrors a reading strategy of the reference parser. |
| `reference.js` | Loads `svelte/compiler`, plus the exact acorn and `@sveltejs/acorn-typescript` module instances the pinned svelte uses, resolved from svelte's own dependencies rather than this repository's. |
| `differential.js` | Corpus listing, reference parse, comparison, categorization, report. |
| `node-map.js` | Reference AST node type ↔ grammar nonterminal table for the top-level comparison. |
| `early-error-codes.json` | Reference parse error codes that the spec treats as early errors. For these the grammar may accept. |
| `test-externals.js` | Checks every reference read site in the corpus (about 17,000) against the externals, plus hand-written negative cases. |
| `EXTERNALS.md` | Exact definitions of the externals, the [TS] parameter and preprocessing, for the notational conventions clause. |
| `KNOWN-DIFFERENCES.md` | Context-sensitive behavior a PEG cannot express, and how the spec and the differential test handle it. |
| `fixtures/mini/spec/` | A small but realistic grammar (Component, script/style, Fragment, Text, Comment, ExpressionTag, RegularElement with attributes and a back-referenced end tag, IfBlock, Identifier) used to test the tooling. |

### How the differential test compares

For each corpus file:

1. Reference: `parse(source, { modern: true })`. If it throws, record the
   error code. The top-level nodes are `fragment.nodes` plus `instance`,
   `module`, `css` and `options`, sorted by start.
2. Grammar: preprocess (strip the BOM, `trimEnd`), compute [TS], and match
   `Component` against the whole text.
3. Classify the result:
   - `match`: both reject, or both accept with equal top-level kinds and spans;
   - `allowed`: the reference rejects with a code from
     `early-error-codes.json` and the grammar accepts;
   - `false-reject @ <rule> near "<construct>"`: the reference accepts and the
     grammar rejects. `<rule>` is the innermost non-helper nonterminal being
     matched at the furthest failure, and `<construct>` is a normalized
     description of the text where that nonterminal started (for example
     `"{#each"`, `"<svelte:head"`, `"<Component"`, `"</element"`);
   - `false-accept <code>`: the grammar accepts what the reference rejects
     with a non-early code;
   - `top-level kind|span|missing|extra`: both accept, but the structure differs;
   - `grammar-exception`: the interpreter threw (for example an undefined
     nonterminal was reached).

The top-level grammar nodes are the outermost parse-tree nodes whose
nonterminal appears in `node-map.js`. Choice nonterminals such as `Node`,
`Element` and `Block` are transparent. If the spec uses a different name for
a construct, add it to `grammarKinds` in `node-map.js`.

### Captures and back-references

`$name:e` matches `e` and binds the matched text to `name`. `$=name` matches
exactly (case-sensitively) the text of the most recent visible binding of
`name`. In `peg.js`:

- Bindings belong to one production invocation. Within it, a later capture of
  the same name wins. A nonterminal call sees the bindings of its callers
  (dynamic scope), and its own bindings are dropped when it returns.
- Captures do not leak out of anything that fails: a failed sequence, a failed
  alternative of `/`, the failed last step of `e*`/`e+`/`e?`. Captures inside
  `&e` and `!e` are always discarded.
- `$=name` with no visible binding fails (the `--try` output shows
  `$=name (nothing captured)`; on a mismatch it shows the expected text).
- Memoization: a rule whose body, or any rule it can call, contains `$=x` is
  memoized per position plus the visible text of each such `x`. Other rules are
  memoized per position only. This is conservative: in the mini fixture every
  rule that can reach `EndTag` (`Component`, `Fragment`, `Node`, `Element`,
  `RegularElement`) is keyed on `tag`, with no measurable cost.

`wellformed.js` adds two warnings:

- `backref-without-capture`: `$=x` in a production where no `$x:` can be in
  scope, i.e. `x` is not captured in that production nor in any production
  that can (transitively) call it. Such a `$=x` always fails. The check
  ignores order within a production, so it can miss a `$=x` that comes before
  the only `$x:`.
- `unused-capture`: `$x:` with no `$=x` anywhere in the grammar.

For nullability, `$=x` is treated as possibly empty and `$x:e` as nullable when
`e` is.

### Performance

The whole corpus (about 5,000 files) takes around 10–20 seconds for the
reference parse plus the PEG on the mini fixture. `test-externals.js` takes
about the same.

## Notes for spec authors

- PEG choice is ordered and possessive. Put longer literals before their
  prefixes (`"instanceof" / "in"`), or put the boundary check inside each
  alternative.
- The reference reads tag and attribute names greedily (up to white space,
  `/`, `>`, and for attributes also `"`, `'`, `=`) and only then validates
  them. Name validation is an early error (`tag_invalid_name`), not grammar.
- Attributes are separated by optional white space, not required white space
  (`<div a="1"b="2">` is accepted). `//` and `/* */` comments may appear
  between attributes.
- Match end tag names with a capture and a back-reference
  (`"<" $tag:ElementName ...` and `EndTag ::= "</" $=tag _ ">"`), see
  KNOWN-DIFFERENCES.md KD-1 and the mini fixture.
- Use `node grammar/check.js --try=<YourProduction> '<input>'` on small inputs
  while writing productions, then run the full differential and read the
  categories that mention your constructs.
