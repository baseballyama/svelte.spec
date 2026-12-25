#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-02) for the syntax errors of the
 * template tags of chapter 10 from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg10TemplateTags02*.lean, Annex D.4): render.special.unknown-tag, render.special.name-whitespace,
 * snippet.syntax.whitespace, snippet.syntax.name, snippet.syntax.parameters-required,
 * snippet.syntax.parameters-invalid and decl.invalid-type.
 *
 * `svelte-model tag-errors` gives the code of the syntax error of a source text (theorems
 * `command_special`, `command_snippet_name`, `command_snippet_parameters`,
 * `command_snippet_unclosed`, `command_snippet_exact`, `command_snippet_type_parameters` and
 * `command_invalid_type`). This script supplies what the model takes
 * as given: for [TS] of the source text and, for the second match, for [TS] true, the results of the
 * ECMAScript and TypeScript parsers for statements, type parameter lists and parameter lists, and the
 * answers of the other external nonterminals (tools/lean-syntax/front.js). The model stops when they
 * are not those of an ECMAScript parser (`consistent`).
 *
 * Each case states the code that it expects, or that the source text is accepted (a near miss); a
 * model that gives another result stops the script.
 *
 *   node tools/lean-packages/10-template-tags-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { externals, preprocess } from "../../grammar/externals.js";
import { JSParser, TSParser } from "../../grammar/reference.js";
import { astItem, BIN } from "../lean-syntax/front.js";

const ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../..",
);
const OUT = path.join(ROOT, "tests/suite/90-formal-pkg-10-template-tags-02");
const check = process.argv.includes("--check");

/**
 * The results of the parsers for one [TS], at every position of the source text where a signature or a
 * declaration can begin. The source texts of this script are ASCII, so that UTF-16 indices are code
 * point offsets.
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 */
function parserTable(text, ts) {
  /** @param {number} i */
  const parser = (i) => {
    const P = /** @type {any} */ (ts ? TSParser : JSParser);
    const p = new P(
      { sourceType: "module", ecmaVersion: 16, locations: true },
      text,
      i,
    );
    p.nextToken();
    return p;
  };
  /** @type {Array<{ start: number, kind: string, pos: number | null }>} */
  const statements = [];
  /** @type {Array<[number, number]>} */
  const typeParameters = [];
  /** @type {Array<[number, number]>} */
  const parameters = [];
  const ctx = { source: text, ts, lfOnly: true, error: null };
  for (let i = 0; i < text.length; i++) {
    if (/^(?:let|const|type)\b/.test(text.slice(i))) {
      try {
        const s = parser(i).parseStatement(null, true, Object.create(null));
        if (s.type === "VariableDeclaration")
          statements.push({ start: i, kind: "declaration", pos: s.end });
        else
          statements.push({
            start: i,
            kind:
              s.type === "ExpressionStatement"
                ? "expressionStatement"
                : "other",
            pos: null,
          });
      } catch (/** @type {any} */ e) {
        if (typeof e.pos !== "number") throw e;
        statements.push({ start: i, kind: "fails", pos: e.pos });
      }
    } else if (ts && text[i] === "<") {
      try {
        const p = parser(i);
        typeParameters.push([
          i,
          p.tsParseTypeParameters(p.tsParseConstModifier).end,
        ]);
      } catch (/** @type {any} */ e) {
        if (typeof e.pos !== "number") throw e;
      }
    } else if (text[i] === "(") {
      // from `(`, the external nonterminal is the parameter list of the parser with its early errors
      const end = externals.SnippetParameters.match(ctx, i);
      if (end >= 0) parameters.push([i + 1, end]);
    }
  }
  return { statements, typeParameters, parameters, annotations: [] };
}

/** The input of `tag-errors` for a source text. @param {string} source */
function tagItem(source) {
  if (/[^\0-\x7f]/.test(source))
    throw new Error("the source texts of this script are ASCII");
  const { text, ts } = preprocess(source);
  const item = astItem(source);
  /** @param {any[]} table the answers without those that the model computes */
  const others = (table) =>
    table.filter(
      (e) =>
        e.external !== "snippetParameters" &&
        e.external !== "lexicalDeclaration",
    );
  return {
    source,
    ts,
    externals: others(item.externals),
    ...(item.externalsTs && { externalsTs: others(item.externalsTs) }),
    parser: parserTable(text, ts),
    parserTs: parserTable(text, true),
  };
}

const TS = `<script lang="ts">\n\tlet x = 1;\n</script>\n\n`;
const UNKNOWN = "render.special.unknown-tag";
const SPACE = "render.special.name-whitespace";
const WS = "snippet.syntax.whitespace";
const NAME = "snippet.syntax.name";
const REQUIRED = "snippet.syntax.parameters-required";
const INVALID = "snippet.syntax.parameters-invalid";
const DECL = "decl.invalid-type";

/**
 * [name, requirement, description, source, code (null when the source text is accepted), legacy mode].
 * Legacy mode is for white space between `{` and the marker, which runes mode forbids
 * (render.special.opening-whitespace).
 * @type {Array<[string, string, string, string, string | null, boolean?]>}
 */
const CASES = [
  [
    "unknown-space",
    UNKNOWN,
    "White space after @ is not followed by a name",
    `{@ html x}`,
    "expected_tag",
  ],
  ["unknown-name", UNKNOWN, "@foo is not a tag", `{@foo x}`, "expected_tag"],
  [
    "unknown-attach",
    UNKNOWN,
    "@attach is not a tag in a fragment, inside an element",
    `<p>{@attach x}</p>`,
    "expected_tag",
  ],
  [
    "unknown-prefix",
    UNKNOWN,
    "A prefix of the name of a tag is not a tag",
    `{@rende x}`,
    "expected_tag",
  ],
  [
    "unknown-case",
    UNKNOWN,
    "The names of the tags are case-sensitive",
    `{@Html x}`,
    "expected_tag",
  ],
  [
    "unknown-marker",
    UNKNOWN,
    "A second @ after @ is not a name",
    `{@@html x}`,
    "expected_tag",
  ],
  [
    "unknown-empty",
    UNKNOWN,
    "A } after @ is not a name",
    `{@}`,
    "expected_tag",
  ],
  [
    "unknown-end",
    UNKNOWN,
    "The source text ends after @ and a prefix of a name",
    `a {@deb`,
    "expected_tag",
  ],
  [
    "unknown-before-space",
    UNKNOWN,
    "In legacy mode, white space before @ changes nothing",
    `{\n\t@foo x}`,
    "expected_tag",
    true,
  ],
  [
    "unknown-nested",
    UNKNOWN,
    "An unknown tag inside a block in an element with an omitted end tag, after a tag that is read",
    `<ul><li>a<li>{#each [1] as n}{@html n}{@let m = n}{/each}</ul>`,
    "expected_tag",
  ],

  [
    "space-html",
    SPACE,
    "@html is directly followed by }",
    `{@html}`,
    "expected_whitespace",
  ],
  [
    "space-html-letter",
    SPACE,
    "@html is directly followed by a letter",
    `{@htmlx}`,
    "expected_whitespace",
  ],
  [
    "space-html-comment",
    SPACE,
    "A comment after @html is not white space",
    `{@html/**/ x}`,
    "expected_whitespace",
  ],
  [
    "space-render",
    SPACE,
    "@render is directly followed by (",
    `{@render(x)}`,
    "expected_whitespace",
  ],
  [
    "space-render-letter",
    SPACE,
    "@render is directly followed by a letter, inside a snippet block and an element",
    `{#snippet s()}<b>{@renders()}</b>{/snippet}`,
    "expected_whitespace",
  ],
  [
    "space-const",
    SPACE,
    "@const is directly followed by {, inside an if block",
    `{#if true}{@const{ c } = { c: 1 }}{/if}`,
    "expected_whitespace",
  ],
  [
    "space-const-letter",
    SPACE,
    "@const is directly followed by a letter, after an else clause",
    `{#if true}a{:else}{@constant = 1}{/if}`,
    "expected_whitespace",
  ],
  [
    "space-end",
    SPACE,
    "The source text ends after @html",
    `<p>a</p>{@html`,
    "expected_whitespace",
  ],
  [
    "space-before",
    SPACE,
    "In legacy mode, white space before @ changes nothing",
    `{ @html}`,
    "expected_whitespace",
    true,
  ],
  [
    "space-debug",
    SPACE,
    "Near miss: @debug needs no white space before } or before its first argument",
    `<script>\n\tlet x = 1;\n</script>\n\n{@debug}{@debug(x)}{@debugx}`,
    null,
  ],

  [
    "snippet-space-paren",
    WS,
    "#snippet is directly followed by (",
    `{#snippet(a)}{/snippet}`,
    "expected_whitespace",
  ],
  [
    "snippet-space-letter",
    WS,
    "#snippet is directly followed by a letter, inside an element",
    `<div>{#snippetfoo()}{/snippet}</div>`,
    "expected_whitespace",
  ],
  [
    "snippet-space-brace",
    WS,
    "#snippet is directly followed by }, inside a key block",
    `{#key 1}{#snippet}{/snippet}{/key}`,
    "expected_whitespace",
  ],
  [
    "snippet-space-end",
    WS,
    "The source text ends after #snippet",
    `{#snippet`,
    "expected_whitespace",
  ],

  [
    "snippet-name-paren",
    NAME,
    "A parameter list without a name",
    `{#snippet (a)}{/snippet}`,
    "expected_identifier",
  ],
  [
    "snippet-name-digit",
    NAME,
    "A digit does not start a name",
    `{#snippet 1a()}{/snippet}`,
    "expected_identifier",
  ],
  [
    "snippet-name-string",
    NAME,
    "A string is not a name, inside an each block",
    `{#each [1] as n}{#snippet 'a'()}{/snippet}{/each}`,
    "expected_identifier",
  ],
  [
    "snippet-name-missing",
    NAME,
    "The opening tag ends after white space",
    `{#snippet }{/snippet}`,
    "expected_identifier",
  ],
  [
    "snippet-name-let",
    NAME,
    "let is a template reserved word",
    `{#snippet let()}{/snippet}`,
    "unexpected_reserved_word",
  ],
  [
    "snippet-name-await",
    NAME,
    "await is a template reserved word",
    `{#snippet await()}{/snippet}`,
    "unexpected_reserved_word",
  ],
  [
    "snippet-name-arguments",
    NAME,
    "arguments is a template reserved word",
    `{#snippet arguments()}{/snippet}`,
    "unexpected_reserved_word",
  ],
  [
    "snippet-name-instanceof",
    NAME,
    "instanceof is a template reserved word, though in is one too",
    `<p>{#snippet\ninstanceof()}{/snippet}</p>`,
    "unexpected_reserved_word",
  ],
  [
    "snippet-name-reserved-only",
    NAME,
    "A template reserved word without a parameter list",
    `{#snippet class}{/snippet}`,
    "unexpected_reserved_word",
  ],
  [
    "snippet-name-accepted",
    NAME,
    "Near miss: names that begin with a template reserved word, and contextual keywords, are names",
    `{#snippet lets()}{/snippet}{#snippet await_()}{/snippet}{#snippet in$()}{/snippet}{#snippet async()}{/snippet}{#snippet of()}{/snippet}`,
    null,
  ],

  [
    "snippet-required",
    REQUIRED,
    "A name without a parameter list",
    `{#snippet foo}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-required-space",
    REQUIRED,
    "White space after the name is not a parameter list, inside an element",
    `<p>{#snippet foo\n}{/snippet}</p>`,
    "expected_token",
  ],
  [
    "snippet-required-word",
    REQUIRED,
    "A second name is not a parameter list",
    `{#snippet foo bar()}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-required-bracket",
    REQUIRED,
    "A pattern is not a parameter list",
    `{#snippet foo[a]}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-required-types",
    REQUIRED,
    "With [TS] true, a parameter list is required after type parameters",
    `${TS}{#snippet foo<T extends (a: string) => void>}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-required-types-space",
    REQUIRED,
    "With [TS] true, a parameter list is required after type parameters and white space",
    `${TS}{#if x}{#snippet foo <T> a}{/snippet}{/if}`,
    "expected_token",
  ],
  [
    "snippet-required-end",
    REQUIRED,
    "The source text ends after the name",
    `{#snippet foo`,
    "expected_token",
  ],
  [
    "snippet-required-retry",
    REQUIRED,
    "TypeScript syntax elsewhere does not change the code of a missing parameter list",
    `{#snippet foo}{/snippet}{x as any}`,
    "expected_token",
  ],
  [
    "snippet-required-retry-types",
    REQUIRED,
    "With [TS] false, type parameters without a parameter list, and TypeScript syntax elsewhere",
    `{#snippet foo<T>}{/snippet}{x as any}`,
    "expected_token",
  ],
  [
    "snippet-required-types-unclosed",
    REQUIRED,
    "With [TS] true, type parameters that are not closed before the end of the source text have the code of bracket matching",
    `${TS}{#snippet foo<T}{/snippet}`,
    "unexpected_eof",
  ],
  [
    "snippet-required-types-literal",
    REQUIRED,
    "With [TS] true, type parameters with a string that is not closed have the code of bracket matching",
    `${TS}{#snippet foo<T extends 'a>(b)}{/snippet}`,
    "unterminated_string_constant",
  ],
  [
    "snippet-required-accepted",
    REQUIRED,
    "Near miss: white space and type parameters before a parameter list",
    `${TS}{#snippet foo\n()}{/snippet}{#snippet bar <T extends () => void> (a: T)}{/snippet}`,
    null,
  ],

  [
    "snippet-invalid-duplicate",
    INVALID,
    "A duplicate parameter name",
    `{#snippet foo(a, a)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-duplicate-pattern",
    INVALID,
    "A duplicate parameter name in a pattern, after a default value with parentheses",
    `<p>{#snippet foo(a = (1, 2), { b: [a] })}{/snippet}</p>`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-await",
    INVALID,
    "await as a parameter",
    `{#snippet foo(await)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-literal",
    INVALID,
    "A literal is not a parameter",
    `{#snippet foo(1)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-rest",
    INVALID,
    "A parameter after a rest parameter, inside a block",
    `{#if true}{#snippet foo(...a, b)}{/snippet}{/if}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-comma",
    INVALID,
    "Two parameters without a comma",
    `{#snippet foo(a b)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-types",
    INVALID,
    "With [TS] true, a duplicate parameter name with type annotations",
    `${TS}{#snippet foo(a: string, a: string)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-type-parameters",
    INVALID,
    "With [TS] true, a duplicate parameter name after type parameters",
    `${TS}{#snippet foo<T>(a: T, a: T)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-type-parameters-comma",
    INVALID,
    "With [TS] true, two parameters without a comma after type parameters",
    `${TS}{#snippet foo<T>(a b)}{/snippet}`,
    "js_parse_error",
  ],
  [
    "snippet-invalid-unclosed",
    INVALID,
    "An invalid parameter list without a closing parenthesis (ExternalSnippetParameters step 6)",
    `{#snippet foo(a b}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-invalid-literal-parenthesis",
    INVALID,
    "An invalid parameter list with an opening parenthesis in a string, which ExternalSnippetParameters step 5 counts",
    `{#snippet foo(a, a, b = '(')}{/snippet}`,
    "expected_token",
  ],
  [
    "snippet-invalid-unclosed-retry",
    INVALID,
    "TypeScript syntax elsewhere does not change the code of an invalid parameter list without a closing parenthesis",
    `{#snippet foo(a b}{/snippet}{x as any}`,
    "expected_token",
  ],
  [
    "snippet-invalid-accepted",
    INVALID,
    "Near miss: distinct names, nested patterns, default values with parentheses and a trailing comma",
    `{#snippet foo(a = (1, 2), { b: [c], ...d } = { b: [3] },)}{/snippet}`,
    null,
  ],

  [
    "decl-var",
    DECL,
    "A var declaration",
    `{var x = 1}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-var-word",
    DECL,
    "The word var alone, after white space",
    `<p>{ var }</p>`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-var-end",
    DECL,
    "The word var at the end of the source text",
    `{var`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-interface",
    DECL,
    "An interface declaration, inside a block",
    `${TS}{#if x}{interface A { a: string }}{/if}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-enum",
    DECL,
    "An enum declaration",
    `${TS}{enum E { A }}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-enum-js",
    DECL,
    "With [TS] false, the word enum followed by other text",
    `{enum+1}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-label",
    DECL,
    "A labeled statement",
    `{type: x}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-type-alias",
    DECL,
    "With [TS] true, a type alias",
    `${TS}<p>{type A = string}</p>`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-const-enum",
    DECL,
    "With [TS] true, a const enum",
    `${TS}{#each [x] as y}{\n\tconst enum E { A }}{/each}`,
    "declaration_tag_invalid_type",
  ],
  [
    "decl-accepted",
    DECL,
    "Near miss: names that begin with one of the words are read as expressions",
    `<script>\n\tlet variable = 1, var_ = 2, enum1 = 3, interfaces = 4, type = 5;\n</script>\n\n{variable}{var_}{enum1}{interfaces}{type}`,
    null,
  ],
];

const outs = JSON.parse(
  execFileSync(BIN, ["tag-errors"], {
    input: JSON.stringify({
      items: CASES.map(([, , , source]) => tagItem(source)),
    }),
    encoding: "utf8",
    maxBuffer: 1 << 26,
  }),
);

const header = `// Generated by tools/lean-packages/10-template-tags-02.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg10TemplateTags02*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @type {string[]} */
const problems = [];
for (const [
  i,
  [name, spec, description, source, code, legacy],
] of CASES.entries()) {
  const o = outs[i];
  if ((o.error?.code ?? null) !== code) {
    problems.push(
      `${name}: the model ${o.ok ? "accepts" : `rejects (${o.error?.code})`} the source text, the case expects ${code ?? "acceptance"}`,
    );
    continue;
  }
  const expect =
    code === null
      ? `kind: 'compile',\n\tcompileOptions: { runes: ${!legacy} }`
      : `kind: 'compile-error',\n\tcompileOptions: { runes: ${!legacy} },\n\terror: { code: ${JSON.stringify(code)} }`;
  files.set(`${name}/main.svelte`, source);
  files.set(
    `${name}/test.js`,
    `${header}
export default defineTest({
	spec: ${JSON.stringify([spec])},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	${expect}
});
`,
  );
}

if (problems.length) throw new Error(problems.join("\n"));

/** @type {string[]} */
const existing = fs.existsSync(OUT)
  ? fs
      .readdirSync(OUT, { recursive: true, withFileTypes: true })
      .filter((e) => !e.isDirectory())
      .map((e) =>
        path
          .relative(OUT, path.join(e.parentPath, e.name))
          .split(path.sep)
          .join("/"),
      )
  : [];
let changed = 0;
for (const [f, text] of files) {
  const p = path.join(OUT, f);
  if (fs.existsSync(p) && fs.readFileSync(p, "utf8") === text) continue;
  changed++;
  if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
  else {
    fs.mkdirSync(path.dirname(p), { recursive: true });
    fs.writeFileSync(p, text);
  }
}
for (const f of existing) {
  if (files.has(f)) continue;
  changed++;
  const p = path.join(OUT, f);
  if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
  else {
    fs.rmSync(p);
    if (fs.readdirSync(path.dirname(p)).length === 0)
      fs.rmdirSync(path.dirname(p));
  }
}
console.log(
  `${CASES.length} tests, ${changed} files ${check ? "out of date" : "written"}`,
);
if (check && changed) process.exit(1);
