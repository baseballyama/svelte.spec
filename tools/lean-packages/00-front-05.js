#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-05) for `@Expression`, `@EachBlockExpression` and
 * `@Pattern` (sec-external-nonterminals) from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg00Front05*.lean, Annex D.4).
 *
 * `svelte-model ecma-note` computes these external nonterminals, and `@Program`, by the steps of their clauses, and
 * decides whether the source text is accepted and which code its syntax error has (`ecma_note`). This script
 * supplies what the model takes from ECMA-262: for each text that the steps parse (the source text, its prefixes before
 * an `as`, and the text U of ExternalPattern), the tokens and the tree of the AssignmentExpression at each position, and for the
 * source text the ends of binding identifiers and property names and the results for statements and parameter lists.
 *
 * Three checks stop the script: a case whose result in the model is not the one it states, a position at which the
 * model and grammar/externals.js give different ends for an external nonterminal, and a case of module-goal whose text is
 * not an error only in strict mode code (`strictError`) at the place that `STRICT` names.
 *
 * For an accepted source text the test checks the HTML of the server: it is computed here from the collection, the
 * context pattern, the index and the expressions that the model reads, evaluated as ECMAScript.
 *
 *   node tools/lean-packages/00-front-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { externals, isWhitespace, preprocess } from "../../grammar/externals.js";
import { JSParser, TSParser } from "../../grammar/reference.js";
import { stripTypes } from "../../tests/harness/compile.js";
import { astItem, BIN } from "../lean-syntax/front.js";

const ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../..",
);
const OUT = path.join(ROOT, "tests/suite/90-formal-pkg-00-front-05");
const check = process.argv.includes("--check");

/** @typedef {{ start: number, tokens: Array<[number, number]>, next: [number, number] | null, invalid: number | null, node: any, error: number | null }} Run */

/** The parsers of the reference, which note whether an error is one of the tokenizer. */
const [JS, TS_] = [JSParser, TSParser].map((Base) => {
  const C = /** @type {any} */ (Base);
  return class extends C {
    lexing = false;
    nextToken() {
      this.lexing = true;
      super.nextToken();
      this.lexing = false;
    }
  };
});

/**
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 * @param {string} sourceType
 * @param {(t: any) => void} [onToken]
 */
function parserAt(text, i, ts, sourceType, onToken) {
  const P = /** @type {any} */ (ts ? TS_ : JS);
  return new P(
    {
      sourceType,
      ecmaVersion: 16,
      locations: true,
      preserveParens: true,
      ...(onToken && { onToken }),
    },
    text,
    i,
  );
}

/** The child nodes in source order. @param {any} n @returns {any[]} */
const children = (n) =>
  Object.entries(n)
    .filter(([k]) => k !== "loc")
    .flatMap(([, v]) => (Array.isArray(v) ? v : [v]))
    .filter((v) => v && typeof v.type === "string" && typeof v.start === "number");

/** The tree of an expression in the form of the model (`NodeJson`). @param {any} n @returns {any} */
function nodeOf(n) {
  const o = { start: n.start, stop: n.end, parts: children(n).map(nodeOf) };
  if (n.type === "ParenthesizedExpression") return { kind: "paren", ...o };
  if (n.type === "SequenceExpression") return { kind: "sequence", ...o };
  if (n.type === "TSAsExpression")
    return { kind: "as", at: n.typeAnnotation.start, ...o };
  if (n.type === "AssignmentExpression")
    return { kind: "assignment", at: n.right.start, ...o };
  return { kind: "other", ...o };
}

/** The outermost template literals. @param {any} n @returns {any[]} */
const templates = (n) =>
  n.type === "TemplateLiteral" || n.type === "TSTemplateLiteralType"
    ? [n]
    : children(n).flatMap(templates);

/**
 * The AssignmentExpression whose first token is the next one from `i`, or null when a comment there is not closed.
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 * @param {string} sourceType
 * @returns {Run | null}
 */
function readRun(text, i, ts, sourceType) {
  /** @type {Map<number, [number, number]>} the consumed tokens; the last reading of a position counts */
  const seen = new Map();
  const p = parserAt(text, i, ts, sourceType, (t) =>
    seen.set(t.start, [t.start, t.end]),
  );
  p.start = -1;
  /** @type {any} */
  let node = null;
  /** @type {any} */
  let error = null;
  try {
    p.nextToken();
    node = p.parseMaybeAssign();
  } catch (/** @type {any} */ e) {
    if (typeof e.pos !== "number") throw e;
    error = e;
  }
  const lexical = error && p.lexing;
  const limit = node ? node.end : lexical ? error.pos : p.start;
  let tokens = [...seen.values()]
    .filter(([a, b]) => a < b && b <= limit)
    .sort((a, b) => a[0] - b[0]);
  if (node) {
    for (const t of templates(node))
      tokens = [
        ...tokens.filter(([a, b]) => b <= t.start || t.end <= a),
        /** @type {[number, number]} */ ([t.start, t.end]),
      ].sort((a, b) => a[0] - b[0]);
    if (tokens[0]?.[0] !== node.start || tokens.at(-1)?.[1] !== node.end)
      throw new Error(`tokens of ${text.slice(node.start, node.end)}`);
  }
  if (tokens.some(([a], k) => k > 0 && a < tokens[k - 1][1]))
    throw new Error(`overlapping tokens in ${text.slice(i)}`);
  const start = tokens[0]?.[0] ?? (p.start < 0 ? (lexical ? error.pos : i) : p.start);
  if (p.start < 0 && !tokens.length) return null;
  return {
    start,
    tokens,
    next: !lexical && p.start < p.end ? [p.start, p.end] : null,
    invalid: lexical ? error.pos : null,
    node: node && nodeOf(node),
    error: error && !lexical ? error.pos : null,
  };
}

/** The expression at `i`, and the operands after each `,`. */
class Texts {
  /** @type {Map<string, Map<number, Run>>} */
  texts = new Map();
  /** @param {boolean} ts @param {string} sourceType */
  constructor(ts, sourceType) {
    this.ts = ts;
    this.sourceType = sourceType;
  }
  /** @param {string} text @param {number} i */
  read(text, i) {
    let runs = this.texts.get(text);
    if (!runs) this.texts.set(text, (runs = new Map()));
    for (;;) {
      const r = readRun(text, i, this.ts, this.sourceType);
      if (!r || runs.has(r.start)) return;
      runs.set(r.start, r);
      if (!r.node || !r.next || text[r.next[0]] !== ",") return;
      i = r.next[1];
    }
  }
  json() {
    return [...this.texts].map(([text, runs]) => ({
      text,
      runs: [...runs.values()],
    }));
  }
}

/** The positions after `#each` and white space. @param {string} text */
const collections = (text) =>
  [...text.matchAll(/#each\s+/g)].map((m) => m.index + m[0].length);
/** The positions at which the content of a script begins. @param {string} text */
const scripts = (text) =>
  [...text.matchAll(/<script[^>]*>/g)].map((m) => m.index + m[0].length);

/**
 * The end of a token at `i` that `read` accepts on its own.
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 * @param {string} sourceType
 * @param {(p: any) => void} read
 */
function leafEnd(text, i, ts, sourceType, read) {
  try {
    const t = parserAt(text, i, ts, sourceType);
    t.nextToken();
    if (t.start !== i) return null;
    const end = t.end;
    const p = parserAt(text.slice(0, end), i, ts, sourceType);
    p.nextToken();
    read(p);
    return p.lastTokEnd === end ? end : null;
  } catch (/** @type {any} */ e) {
    if (typeof e.pos !== "number") throw e;
    return null;
  }
}

/**
 * The tables of one parser (`EcmaTable`).
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 * @param {'module' | 'script'} sourceType
 */
function ecmaTable(text, ts, sourceType) {
  const texts = new Texts(ts, sourceType);
  /** @type {Array<[number, number]>} */
  const bindingIdentifiers = [];
  /** @type {Array<[number, number]>} */
  const propertyNames = [];
  for (let i = 0; i < text.length; i++) {
    if (isWhitespace(text.charCodeAt(i))) continue;
    if (!text.startsWith("//", i) && !text.startsWith("/*", i))
      texts.read(text, i);
    if (/[A-Za-z_$\\]/.test(text[i])) {
      const e = leafEnd(text, i, ts, sourceType, (p) =>
        p.checkLValSimple(p.parseIdent(), 2),
      );
      if (e !== null) bindingIdentifiers.push([i, e]);
    }
    if (/[\w$\\"'.]/.test(text[i])) {
      const e = leafEnd(text, i, ts, sourceType, (p) =>
        p.parsePropertyName(p.startNode()),
      );
      if (e !== null) propertyNames.push([i, e]);
    }
  }
  // steps 2b to 2e of ExternalEachBlockExpression: the text before each `as`
  for (const c of collections(text)) {
    for (let k = c + 1; k < text.length; k++) {
      if (!text.startsWith("as", k)) continue;
      texts.read(text.slice(0, k), c);
    }
  }
  // step 5 of ExternalPattern: the text U for each `:`, and its prefixes before an `=`
  for (let c = 5; ts && c <= text.length; c++) {
    if (text[c - 1] !== ":") continue;
    const U =
      text.slice(0, c - 5) +
      "_ as " +
      text.slice(c).replace(/\?(?=\s*:)/g, " ");
    texts.read(U, c - 5);
    for (let b = c; b < U.length; b++)
      if (U[b] === "=") texts.read(U.slice(0, b), c - 5);
  }
  /** @type {Array<[number, number]>} */
  const programs = [];
  for (const i of scripts(text)) {
    if (sourceType === "module") {
      const ctx = { source: text, ts, lfOnly: true, error: null };
      const k = externals.Program.match(ctx, i);
      if (k >= 0) programs.push([i, k]);
    } else {
      const k = i + text.slice(i).search(/<\/script\s*>/);
      try {
        const P = /** @type {any} */ (ts ? TSParser : JSParser);
        P.parse(text.slice(i, k), { sourceType, ecmaVersion: 16, locations: true });
        programs.push([i, k]);
      } catch {}
    }
  }
  return {
    texts: texts.json(),
    bindingIdentifiers,
    propertyNames,
    programs,
    parser: parserTable(text, ts, sourceType),
  };
}

/**
 * The results of the parser for the declarations and the parameter lists of the source text.
 * @param {string} text
 * @param {boolean} ts
 * @param {'module' | 'script'} sourceType
 */
function parserTable(text, ts, sourceType) {
  /** @type {Array<{ start: number, kind: string, pos: number | null }>} */
  const statements = [];
  /** @type {Array<[number, number]>} */
  const parameters = [];
  const ctx = { source: text, ts, lfOnly: true, error: null };
  for (let i = 0; i < text.length; i++) {
    if (/^(?:let|const|type)\b/.test(text.slice(i))) {
      try {
        const p = parserAt(text, i, ts, sourceType);
        p.nextToken();
        const s = p.parseStatement(null, true, Object.create(null));
        const kind =
          s.type === "VariableDeclaration"
            ? "declaration"
            : s.type === "ExpressionStatement"
              ? "expressionStatement"
              : "other";
        statements.push({
          start: i,
          kind,
          pos: kind === "declaration" ? s.end : null,
        });
      } catch (/** @type {any} */ e) {
        if (typeof e.pos !== "number") throw e;
        statements.push({ start: i, kind: "fails", pos: e.pos });
      }
    } else if (text[i] === "(") {
      const end =
        sourceType === "module"
          ? externals.SnippetParameters.match(ctx, i)
          : scriptParameters(text, i, ts);
      if (end >= 0) parameters.push([i + 1, end]);
    }
  }
  return { statements, typeParameters: [], parameters, annotations: [] };
}

/**
 * The end of the parameter list whose `(` is at `i`, for the Script goal symbol, or -1.
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 */
function scriptParameters(text, i, ts) {
  const P = /** @type {any} */ (ts ? TSParser : JSParser);
  for (let k = i; (k = text.indexOf(")", k)) >= 0; ) {
    k++;
    try {
      P.parse(`${text.slice(i, k)} => 0`, { sourceType: "script", ecmaVersion: 16, locations: true });
      return k;
    } catch {}
  }
  return -1;
}

/** The text around a match, with which it is parsed. @type {Record<string, [string, string]>} */
const AROUND = {
  expression: ["(", "\n)"],
  eachBlockExpression: ["(", "\n)"],
  pattern: ["(", "\n) => 0"],
  snippetParameters: ["", " => 0"],
  lexicalDeclaration: ["", ""],
  program: ["", ""],
};

/**
 * The source ranges of the TypeScript syntax in one match with [TS] true (sec-grammar-notation-ts-retry).
 * @param {string} text
 * @param {{ external: string, start: number, stop: number }} match
 */
function typescriptNodes(text, { external, start, stop }) {
  const [before, after] = AROUND[external];
  const parse = (/** @type {string} */ close) =>
    /** @type {any} */ (TSParser).parse(
      " ".repeat(start - before.length) +
        before +
        text.slice(start, stop) +
        close +
        after,
      { sourceType: "module", ecmaVersion: 16, locations: true },
    );
  // without `as`, the match of a collection in parentheses ends before the `)`
  // (notation.external.each-expression.no-as-parentheses)
  let program;
  for (let n = 0; !program; n++) {
    try {
      program = parse(")".repeat(n));
    } catch (error) {
      if (external !== "eachBlockExpression" || n >= 5) throw error;
    }
  }
  /** @type {Array<[number, number]>} */
  const nodes = [];
  (function walk(/** @type {any} */ n) {
    if (n.type.startsWith("TS")) nodes.push([n.start, n.end]);
    children(n).forEach(walk);
  })(program);
  return nodes;
}

/** The input of `ecma-note` for a source text. @param {string} source */
function ecmaItem(source) {
  if (/[^\0-\x7f]/.test(source))
    throw new Error("the source texts of this script are ASCII");
  const { text, ts } = preprocess(source);
  const item = astItem(source);
  const queries = [];
  for (let i = 0; i < text.length; i++) {
    if (isWhitespace(text.charCodeAt(i))) continue;
    queries.push({ ext: "expression", start: i });
    queries.push({ ext: "pattern", start: i });
  }
  for (const i of collections(text))
    queries.push({ ext: "eachBlockExpression", start: i });
  for (const i of scripts(text)) queries.push({ ext: "program", start: i });
  for (const m of text.matchAll(/\b(?:let|const|type)\b/g))
    queries.push({ ext: "lexicalDeclaration", start: m.index });
  // the position after the `(`, for `strictError` only
  for (const m of text.matchAll(/#snippet \w+\(/g))
    queries.push({ ext: "snippetParameters", start: m.index + m[0].length });
  return {
    source,
    ts,
    externals: item.externals.filter((/** @type {any} */ e) =>
      /^(?:unicode|styleSheet)/.test(e.external),
    ),
    module: ecmaTable(text, ts, "module"),
    moduleTs: ecmaTable(text, true, "module"),
    script: ecmaTable(text, ts, "script"),
    typed: (item.externalsTs ?? [])
      .filter((/** @type {any} */ e) => e.stop !== null && AROUND[e.external])
      .map((/** @type {any} */ e) => ({
        ext: e.external,
        start: e.start,
        end: e.stop,
        nodes: typescriptNodes(text, e),
      })),
    queries,
  };
}

const TS = `<script lang="ts">\n\tlet items: any = [{ a: 1, b: 2 }, { a: 3, b: 4 }];\n\tlet n = 5;\n</script>\n\n`;
const DATA = `<script>\n\tlet items = [{ a: 1, b: 2 }, { a: 3, b: 4 }];\n\tlet n = 5;\n</script>\n\n`;
const PAIRS = `<script>\n\tlet items = [[1, 2, 3], [4, 5, 6]];\n\tlet n = 5;\n</script>\n\n`;
const E = "notation.external.";
const GOAL = E + "module-goal";
const COMMENTS = E + "expression.comments";
const SEQUENCE = E + "expression.sequence";
const NEXT = E + "expression.next-token";
const STOPS = E + "expression.stops";
const NO_AS = E + "each-expression.no-as";
const NO_AS_PAREN = E + "each-expression.no-as-parentheses";
const TS_AS = E + "each-expression.ts-as";
const HIDDEN = E + "each-expression.hidden-suffix";
const NAME = E + "pattern.identifier";
const DESTRUCT = E + "pattern.destructuring";
const P_COMMENTS = E + "pattern.comments";
const INVALID = E + "pattern.error-invalid";
const TYPE = E + "pattern.type-annotation";
const BINDING = E + "pattern.binding";

/**
 * [name, requirements, description, source, result]. The result is a code; or null: the source text is accepted; or what the model has
 * to read: the texts of the collection, the context and the index of the each block, or those of the expressions in the expression tags, and
 * the test then checks the HTML.
 * @type {Array<[string, string[], string, string, string | null | { each: [string, string | null, string | null] } | { tags: string[] }]>}
 */
const CASES = [
  ["comment-block", [COMMENTS], "A } in a block comment before the expression", "{/* } */ 1}", { tags: ["1"] }],
  ["comment-line", [COMMENTS], "A } in a line comment after the expression", "{1 // }\n}", { tags: ["1"] }],
  ["comment-quotes", [COMMENTS], "Brackets and quotation marks in comments before, inside and after an expression", DATA + "<p>{// ' }\nn /* ` { */ + /* \" ) */ 1 /* } */ /* } */}</p>", { tags: ["n /* ` { */ + /* \" ) */ 1"] }],
  ["comment-places", [COMMENTS], "A } in a comment in an attribute, an if block, a key block and an html tag", "<p title={/* } */ 1 /* } */}></p>{#if /* } */ true}{#key 1 /* } */}{@html /* } */ 1}{/key}{/if}", null],
  ["comment-slash", [COMMENTS], "Near miss: a slash after the expression is a division", "{1 / }", "js_parse_error"],
  ["sequence-two", [SEQUENCE], "The value of a comma expression is that of its last operand", DATA + "{n, 1}", { tags: ["n, 1"] }],
  ["sequence-effects", [SEQUENCE], "Every operand of a comma expression is evaluated, in order", DATA + "{items.push(1), items.push(2), items.length}", { tags: ["items.push(1), items.push(2), items.length"] }],
  ["sequence-parentheses", [SEQUENCE], "Comma expressions in parentheses and in an arrow function", DATA + "{(1, 2), ((x) => (x, x + 1))(n)}", { tags: ["(1, 2), ((x) => (x, x + 1))(n)"] }],
  ["sequence-places", [SEQUENCE], "Comma expressions in an attribute, an if block and an html tag", "<p title={1, 2}></p>{#if 0, 1}{@html 1, 2}{/if}", null],
  ["sequence-trailing", [SEQUENCE], "Near miss: a comma without an operand after it", "{1, }", "js_parse_error"],
  ["next-token-at", [NEXT], "An @ follows a complete expression", DATA + "{n @}", "js_parse_error"],
  ["next-token-incomplete", [NEXT], "An @ follows an incomplete expression", DATA + "{n + @}", "js_parse_error"],
  ["next-token-operand", [NEXT], "A # follows the second operand of a comma expression", DATA + "{n, n # }", "js_parse_error"],
  ["next-token-string", [NEXT], "A string that is not closed follows an expression", DATA + "{n '}", "js_parse_error"],
  ["next-token-template", [NEXT], "A template that is not closed follows an expression", DATA + "{n `}", "js_parse_error"],
  ["next-token-comment", [NEXT], "A comment that is not closed follows an expression", DATA + "{n /* }", "js_parse_error"],
  ["next-token-block", [NEXT], "An @ follows the test of an if block", DATA + "{#if n @}{/if}", "js_parse_error"],
  ["next-token-html", [NEXT], "A backslash follows the expression of an html tag", DATA + "{@html n \\ }", "js_parse_error"],
  ["next-token-else-if", [NEXT], "An @ follows the test of an else if clause", DATA + "{#if n}{:else if n @}{/if}", "js_parse_error"],
  ["next-token-key", [NEXT], "A string that is not closed follows the key of an each block", DATA + "{#each items as item (item.a ')}{/each}", "js_parse_error"],
  ["next-token-spread", [NEXT], "An @ follows the expression of a spread attribute", DATA + "<p {...n @}></p>", "js_parse_error"],
  ["next-token-attribute", [NEXT], "An @ follows the expression of an attribute", DATA + "<p title={n @}></p>", "js_parse_error"],
  ["stops-semicolon", [STOPS], "A ; follows the expression", DATA + "{n;}", "expected_token"],
  ["stops-statement", [STOPS], "A ; and another expression follow the expression", DATA + "{n; n}", "expected_token"],
  ["stops-parenthesis", [STOPS], "A ) follows the expression", DATA + "{n)}", "expected_token"],
  ["stops-operand", [STOPS], "A ; follows a comma expression after a comment", DATA + "{n, n /* } */;}", "expected_token"],
  ["stops-block", [STOPS], "A ; follows the test of an if block", DATA + "{#if n;}{/if}", "expected_token"],
  ["goal-octal", [GOAL], "A legacy octal literal in an expression tag", "{010}", "js_parse_error"],
  ["goal-octal-escape", [GOAL], "A legacy octal escape sequence in a string", "{'\\01'}", "js_parse_error"],
  ["goal-with", [GOAL], "A with statement in a function in an expression tag", "{() => { with ({}) {} }}", "js_parse_error"],
  ["goal-delete", [GOAL], "delete of an identifier in an expression tag", DATA + "{delete n}", "js_parse_error"],
  ["goal-script", [GOAL], "A with statement in the instance script", "<script>\n\twith ({}) {}\n</script>", "js_parse_error"],
  ["goal-script-module", [GOAL], "A legacy octal literal in the module script", "<script module>\n\tlet x = 010;\n</script>", "js_parse_error"],
  ["goal-attribute", [GOAL], "A legacy octal literal in an attribute", "<p title={010}></p>", "js_parse_error"],
  ["goal-if", [GOAL], "A legacy octal literal in the test of an if block", "{#if 010}{/if}", "js_parse_error"],
  ["goal-each", [GOAL], "A legacy octal literal in the collection of an each block", "{#each [010] as n}{n}{/each}", "js_parse_error"],
  ["goal-html", [GOAL], "A legacy octal literal in an html tag", "{@html 010}", "js_parse_error"],
  ["goal-pattern", [GOAL], "A legacy octal literal in a default value of a context pattern", DATA + "{#each items as { a = 010 }}{a}{/each}", "js_parse_error"],
  ["goal-declaration", [GOAL], "A legacy octal literal in a declaration tag", "{#if true}{let x = 010}{/if}", "js_parse_error"],
  ["goal-snippet", [GOAL], "A legacy octal literal in a parameter of a snippet block", "{#snippet f(a = 010)}{a}{/snippet}", "js_parse_error"],
  ["goal-key", [GOAL], "A legacy octal literal in the key of an each block", "{#each [1] as n (010)}{n}{/each}", "js_parse_error"],
  ["goal-spread", [GOAL], "A legacy octal literal in a spread attribute", "<p {...{ title: 010 }}></p>", "js_parse_error"],
  ["goal-value", [GOAL], "A legacy octal literal in the pattern of an await block", "{#await [] then [a = 010]}{a}{/await}", "js_parse_error"],
  ["goal-accepted", [GOAL], "Near miss: an octal literal with a prefix, and an escaped U+0000 that no digit follows", "<p>{0o10}{'\\0'.length}</p>", { tags: ["0o10", "'\\0'.length"] }],
  ["no-as-index", [NO_AS], "The name after the , is the index", DATA + "{#each items, i}{i}{/each}", { each: ["items", null, "i"] }],
  ["no-as-space", [NO_AS], "White space and line feeds around the , of the index", DATA + "{#each items\n,\n\ti }{i}{/each}", { each: ["items", null, "i"] }],
  ["no-as-key", [NO_AS], "A key follows the index", DATA + "{#each items, i (i)}{i}{/each}", { each: ["items", null, "i"] }],
  ["no-as-commas", [NO_AS], "Commas inside the collection do not end it", DATA + "{#each [n, n].concat(1, 2), i}{i}{/each}", { each: ["[n, n].concat(1, 2)", null, "i"] }],
  ["no-as-two", [NO_AS], "Two names after the collection", DATA + "{#each items, i, j}{/each}", "expected_token"],
  ["no-as-parentheses", [NO_AS_PAREN], "Parentheses around the whole collection, without as", DATA + "{#each (items)}{/each}", "expected_token"],
  ["no-as-parentheses-nested", [NO_AS_PAREN], "Several parentheses around the whole collection", DATA + "{#each ( (items) ) }{/each}", "expected_token"],
  ["no-as-parentheses-index", [NO_AS_PAREN], "Parentheses around the whole collection before an index", DATA + "{#each (items), i}{i}{/each}", "expected_token"],
  ["no-as-parentheses-sequence", [NO_AS_PAREN], "Parentheses around a comma expression", DATA + "{#each (n, items)}{/each}", "expected_token"],
  ["no-as-parentheses-part", [NO_AS_PAREN], "Parentheses around a part of the collection", DATA + "{#each (items).concat(items)}a{/each}", { each: ["(items).concat(items)", null, null] }],
  ["no-as-parentheses-ts", [NO_AS_PAREN], "A type assertion in parentheses around the whole collection", TS + "{#each (items as any[])}{/each}", "expected_token"],
  ["no-as-number", [NO_AS], "The second operand is a number, which is no index", DATA + "{#each items, 1}{/each}", "expected_identifier"],
  ["as-index", [NO_AS, NAME], "Near miss: with an as clause the index follows the context", DATA + "{#each items as item, i}{item.a}{i}{/each}", { each: ["items", "item", "i"] }],
  ["ts-as", [TS_AS], "The last as is that of the each block", TS + "{#each items as any[] as item}{item.a}{/each}", { each: ["items as any[]", "item", null] }],
  ["ts-as-three", [TS_AS], "Two type assertions before the as of the each block", TS + "{#each items as unknown as any[] as item, i}{item.b}{i}{/each}", { each: ["items as unknown as any[]", "item", "i"] }],
  ["ts-as-pattern", [TS_AS, HIDDEN], "A context pattern after a type assertion, with a default value", TS + "{#each items as any[] as { a, c = 7 }}{a}{c}{/each}", { each: ["items as any[]", "{ a, c = 7 }", null] }],
  ["ts-as-parentheses", [TS_AS], "A type assertion in parentheses is not given back", TS + "{#each (items as any[]) as item}{item.a}{/each}", { each: ["(items as any[])", "item", null] }],
  ["ts-as-operator", [TS_AS], "The as expression is the right operand of an operator", TS + "{#each n && items as item}{item.a}{/each}", { each: ["n && items", "item", null] }],
  ["ts-as-only", [TS_AS], "The only as is that of the each block, so that any[] is no context", TS + "{#each items as any[], i}{/each}", "expected_token"],
  ["hidden", [HIDDEN], "{ a = 1 } is no type, so that it is the context", TS + "{#each items as { c = 1 }}{c}{/each}", { each: ["items", "{ c = 1 }", null] }],
  ["hidden-name", [HIDDEN], "The letters as in a name before the failure are hidden first", TS + "{#each items as { fasten = 1 }, i}{fasten}{i}{/each}", { each: ["items", "{ fasten = 1 }", "i"] }],
  ["hidden-string", [HIDDEN], "The word as in a default value after the failure is not hidden", TS + "{#each items as { c = ' as ' }}{c}{/each}", { each: ["items", "{ c = ' as ' }", null] }],
  ["hidden-none", [HIDDEN], "Near miss: no as precedes the failure", TS + "{#each { c = 1 } as c}{c}{/each}", "js_parse_error"],
  ["name", [NAME], "A name that begins with a reserved word and one with _ and a digit", DATA + "{#each items as if_1}{if_1.a}{/each}{#await 1 then _2}{_2}{/await}", null],
  ["name-member", [NAME], "A member expression begins with a name, after which the tag has to end", DATA + "{#each items as a.b}{/each}", "expected_token"],
  ["name-escape", [NAME], "A Unicode escape sequence is no Identifier of a component", DATA + "{#each items as \\u0061}{/each}", "expected_pattern"],
  ["object", [DESTRUCT], "Names, a renamed property, a nested pattern and a rest element", DATA + "{#each items as { a, b: { length = n }, ...rest }}{a}{length}{rest.a}{/each}", { each: ["items", "{ a, b: { length = n }, ...rest }", null] }],
  ["object-brackets", [DESTRUCT], "Brackets in string and template literals of default values", DATA + "{#each items as { c = \"}\", d = `]${'}'}`, e = [']'] }}{c}{d}{e[0]}{/each}", { each: ["items", "{ c = \"}\", d = `]${'}'}`, e = [']'] }", null] }],
  ["object-regexp", [DESTRUCT], "A bracket in a regular expression literal of a default value", DATA + "{#each items as { c = /[}]/.source }}{c}{/each}", { each: ["items", "{ c = /[}]/.source }", null] }],
  ["object-keys", [DESTRUCT], "A string, a number and a computed key", DATA + "{#each items as { \"a\": x, 0: y = 8, [`${'b'}`]: z }}{x}{y}{z}{/each}", { each: ["items", "{ \"a\": x, 0: y = 8, [`${'b'}`]: z }", null] }],
  ["array", [DESTRUCT], "An elision, a default value and a rest element with a nested pattern", PAIRS + "{#each items as [, b = 1, ...[c, d = (n, 9)]], i}{b}{c}{d}{i}{/each}", { each: ["items", "[, b = 1, ...[c, d = (n, 9)]]", "i"] }],
  ["pattern-places", [DESTRUCT], "Patterns in an await block, a catch clause and a const tag", "{#await { a: [1] } then { a: [b = '}'] }}{b}{:catch { message = ']' }}{message}{/await}{#if true}{@const [x, { y = '}' }] = [1, {}]}{x}{y}{/if}", null],
  ["pattern-comment", [P_COMMENTS], "Comments without a bracket between the tokens of a pattern", DATA + "{#each items as { /* x, */ a // , y\n, /**/ b /* = 1 */ }}{a}{b}{/each}", { each: ["items", "{ /* x, */ a // , y\n, /**/ b /* = 1 */ }", null] }],
  ["pattern-comment-bracket", [P_COMMENTS], "A bracket in a comment does not end a pattern", DATA + "{#each items as { a /* } */, b // ]\n }}{a}{b}{/each}", { each: ["items", "{ a /* } */, b // ]\n }", null] }],
  ["invalid-names", [INVALID], "Two names without a , between them", DATA + "{#each items as { a b }}{/each}", "js_parse_error"],
  ["invalid-rest", [INVALID], "A , follows the rest element of an array pattern", PAIRS + "{#each items as [...a, ]}{/each}", "js_parse_error"],
  ["invalid-rest-pattern", [INVALID], "The rest element of an object pattern is a pattern", DATA + "{#each items as { ...{ a } }}{/each}", "js_parse_error"],
  ["invalid-reserved", [INVALID], "The name eval in a pattern", DATA + "{#each items as { eval }}{/each}", "js_parse_error"],
  ["invalid-await", [INVALID], "A number in the pattern of an await block", "{#await 1 then [1]}{/await}", "js_parse_error"],
  ["invalid-const", [INVALID], "The target of a property is absent in a const tag", "{#if true}{@const { a: } = {}}{/if}", "js_parse_error"],
  ["binding-member", [BINDING], "A member expression is a target of an object pattern", DATA + "{#each items as { a: n.x }}{/each}", "js_parse_error"],
  ["binding-element", [BINDING], "A computed member expression is an element of an array pattern", PAIRS + "{#await items then [n[0]]}{/await}", "js_parse_error"],
  ["binding-parentheses", [BINDING], "A name in parentheses is no binding identifier", PAIRS + "{#each items as [(a)]}{/each}", "js_parse_error"],
  ["binding-shorthand", [BINDING], "A member expression in the place of a property", DATA + "{#each items as { a.b }}{/each}", "js_parse_error"],
  ["binding-call", [BINDING], "A call is an element of an array pattern", PAIRS + "{#each items as [n()]}{/each}", "js_parse_error"],
  ["annotation", [TYPE], "A type annotation after a name, before the index and the key", TS + "{#each items as item: { a: number }, i (item.a)}{item.a}{i}{/each}", { each: ["items", "item: { a: number }", "i"] }],
  ["annotation-pattern", [TYPE], "A type annotation with an optional property after an object pattern", TS + "{#each items as { a }: { a?: number }}{a}{/each}", { each: ["items", "{ a }: { a?: number }", null] }],
  ["annotation-places", [TYPE], "Type annotations in an await block and a const tag with an initializer", TS + "{#await 1 then v: number}{v}{/await}{#if true}{@const x: number = n}{@const [y]: [number, string?] = [1]}{x}{y}{/if}", null],
  ["annotation-missing", [TYPE], "The type after the : is absent", TS + "{#each items as item: }{/each}", "js_parse_error"],
  ["annotation-javascript", [TYPE], "Near miss: a type annotation without TypeScript", DATA + "{#each items as item: any}{/each}", "js_parse_error"],
];

/**
 * The rejected cases of module-goal: the external nonterminal of the place, and the text there, which only the parser for
 * Script accepts.
 * @type {Record<string, [string, string]>}
 */
const STRICT = {
  "goal-octal": ["expression", "010"],
  "goal-octal-escape": ["expression", "'"],
  "goal-with": ["expression", "() =>"],
  "goal-delete": ["expression", "delete n"],
  "goal-script": ["program", "\n\twith"],
  "goal-script-module": ["program", "\n\tlet x"],
  "goal-attribute": ["expression", "010"],
  "goal-if": ["expression", "010"],
  "goal-each": ["eachBlockExpression", "[010]"],
  "goal-html": ["expression", "010"],
  "goal-pattern": ["pattern", "{ a = 010 }"],
  "goal-declaration": ["lexicalDeclaration", "let x"],
  "goal-snippet": ["snippetParameters", "a = 010"],
  "goal-key": ["expression", "010"],
  "goal-spread": ["expression", "{ title"],
  "goal-value": ["pattern", "[a = 010]"],
};

const items = CASES.map(([, , , s]) => ecmaItem(s));
const outs = JSON.parse(
  execFileSync(BIN, ["ecma-note"], {
    input: JSON.stringify({ items }),
    encoding: "utf8",
    maxBuffer: 1 << 28,
  }),
);

/** @type {string[]} */
const problems = [];
/** @param {string} s @param {number} i */
const skip = (s, i) => {
  while (i < s.length && isWhitespace(s.charCodeAt(i))) i++;
  return i;
};

/**
 * What the model reads in a source text, and the HTML that follows from it.
 * @param {string} source
 * @param {any} item
 * @param {any} out
 */
function render(source, item, out) {
  const { text } = preprocess(source);
  /** @type {Map<string, any>} */
  const at = new Map(
    item.queries.map((/** @type {any} */ q, /** @type {number} */ i) => [
      `${q.ext}:${q.start}`,
      out.answers[i],
    ]),
  );
  const head = /^<script[^>]*>([^]*?)<\/script>\s*/.exec(text);
  const begin = head ? head[0].length : 0;
  /** @type {string[]} */
  const tags = [];
  /** A JavaScript template literal for the content from `i` up to `end`. @param {number} i @param {number} end */
  const content = (i, end) => {
    let js = "`";
    while (i < end) {
      if (text[i] !== "{") {
        js += text[i++].replace(/[`$\\]/, "\\$&");
        continue;
      }
      const a = at.get(`expression:${skip(text, i + 1)}`);
      const expression = text.slice(a.node.start, a.node.stop);
      tags.push(expression);
      js += "${(" + expression + "\n) ?? ''}";
      i = skip(text, a.stop) + 1;
    }
    return js + "`";
  };
  /** @type {[string, string | null, string | null] | undefined} */
  let each;
  let js;
  const open = /^\{#each\s+/.exec(text.slice(begin));
  if (open) {
    const c = begin + open[0].length;
    const a = at.get(`eachBlockExpression:${c}`);
    // the `as` that is given back can be inside the expression, whose range still includes it
    const collection = text
      .slice(a.node.start, Math.min(a.node.stop, a.stop))
      .trimEnd();
    let i = a.stop;
    /** @type {string | null} */
    let context = null;
    if (text.startsWith("as", i)) {
      const k = skip(text, i + 2);
      i = at.get(`pattern:${k}`).stop;
      context = text.slice(k, i);
    }
    const index = /^\s*,\s*(\w+)/.exec(text.slice(i));
    if (index) i += index[0].length;
    const key = /^\s*\(/.exec(text.slice(i));
    if (key) i = text.indexOf(")", i) + 1;
    i = skip(text, i);
    if (text[i] !== "}") throw new Error(`the tag does not end: ${text}`);
    each = [collection, context, index && index[1]];
    js = `Array.from(${collection}\n).map((${context ?? "_"}\n, ${index?.[1] ?? "__"}) => ${content(i + 1, text.indexOf("{/each}"))}).join("")`;
  } else js = content(begin, text.length);
  const program = `${head?.[1] ?? ""}\n;globalThis.__html = ${js};`;
  new Function(stripTypes(program, "expected.ts"))();
  return { each, tags, html: /** @type {any} */ (globalThis).__html };
}

const header = `// Generated by tools/lean-packages/00-front-05.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front05*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, [name, spec, description, source, result]] of CASES.entries()) {
  const o = outs[i];
  const { text, ts } = preprocess(source);
  // the model and grammar/externals.js agree at every position
  for (const [k, { ext, start }] of items[i].queries.entries()) {
    if (ext === "snippetParameters") continue;
    const ctx = { source: text, ts, lfOnly: true, error: null };
    const end = externals[ext[0].toUpperCase() + ext.slice(1)].match(ctx, start);
    if ((o.answers[k].stop ?? -1) !== end)
      problems.push(
        `${name}: ${ext} at ${start} (${JSON.stringify(text.slice(start, start + 20))}): model ${o.answers[k].stop}, grammar/externals.js ${end}`,
      );
  }
  const code = typeof result === "string" ? result : null;
  if ((o.code ?? null) !== code) {
    problems.push(
      `${name}: the model ${o.ok ? "accepts" : `rejects (${o.code})`} the source text, the case expects ${code ?? "acceptance"}`,
    );
    continue;
  }
  // a text that the parser for Script accepts: only strict mode code makes it an error
  if (spec.includes(GOAL) && code !== null) {
    const [ext, at] = STRICT[name] ?? [];
    const k = items[i].queries.findIndex(
      (/** @type {any} */ q) => q.ext === ext && q.start === text.indexOf(at),
    );
    if (o.answers[k]?.strictError !== true)
      problems.push(`${name}: the text is not an error only in strict mode code`);
  }
  let expect;
  if (code !== null)
    expect = `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(code)} }`;
  else if (result === null) expect = `kind: 'compile'`;
  else {
    const read = render(source, items[i], o);
    const [got, want] =
      "each" in /** @type {any} */ (result)
        ? [read.each, /** @type {any} */ (result).each]
        : [read.tags, /** @type {any} */ (result).tags];
    if (JSON.stringify(got) !== JSON.stringify(want))
      problems.push(`${name}: the model reads ${JSON.stringify(got)}, the case expects ${JSON.stringify(want)}`);
    expect = `kind: 'ssr',\n\thtml: ${JSON.stringify(read.html)}`;
  }
  files.set(`${name}/main.svelte`, source);
  files.set(
    `${name}/test.js`,
    `${header}
export default defineTest({
	spec: ${JSON.stringify(spec)},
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
for (const [f, content] of files) {
  const p = path.join(OUT, f);
  if (fs.existsSync(p) && fs.readFileSync(p, "utf8") === content) continue;
  changed++;
  if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
  else {
    fs.mkdirSync(path.dirname(p), { recursive: true });
    fs.writeFileSync(p, content);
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
