#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-06) for `@SnippetParameters`, `@LexicalDeclaration`,
 * `@Program` and `@StyleSheet` (sec-external-nonterminals) from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg00Front06*.lean, Annex D.4).
 *
 * `svelte-model parts-note` computes these external nonterminals by the steps of their clauses, and decides whether the
 * source text is accepted and which code its syntax error has (`parts_note`). This script supplies what the model takes
 * from ECMA-262 and TypeScript (`Parts`), read from the parsers of the reference: the tokens and the tree of the
 * AssignmentExpression at each position, the ends of names and of type annotations, type parameter lists, the ranges with an
 * early error, and for the text of a script the ends of its tokens, the tokens of a ModuleItemList, and the names that it
 * declares and exports. It never says where a parameter list, a declaration, a script or a style sheet ends.
 *
 * Three checks stop the script: a case whose result in the model is not the one it states, a position at which the
 * model and grammar/externals.js give different ends for an external nonterminal, and a script for which the model and
 * the parser do not agree whether it is a Module with all early errors of ECMA-262 (`isModule`).
 *
 * For an accepted source text the test checks the HTML of the server, which is computed here from what the model reads
 * (the parameter lists, the declarations, the expressions, and the ends of the scripts and the style sheets), evaluated as
 * ECMAScript.
 *
 *   node tools/lean-packages/00-front-06.js [--check]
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
const OUT = path.join(ROOT, "tests/suite/90-formal-pkg-00-front-06");
const check = process.argv.includes("--check");

const OPTIONS = { sourceType: "module", ecmaVersion: 16, locations: true };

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

/** The same parsers, which note the early errors that acorn calls recoverable, and go on. */
const [JSEarly, TSEarly] = [JSParser, TSParser].map((Base) => {
  const C = /** @type {any} */ (Base);
  return class extends C {
    /** @param {number} _pos @param {string} message */
    raiseRecoverable(_pos, message) {
      (this.early ??= []).push(message);
    }
  };
});

/** @param {any} e */
function position(e) {
  if (typeof e?.pos !== "number") throw e;
  return e.pos;
}

/**
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 * @param {(t: any) => void} [onToken]
 */
function parserAt(text, i, ts, onToken) {
  const P = /** @type {any} */ (ts ? TS_ : JS);
  return new P(
    { ...OPTIONS, preserveParens: true, ...(onToken && { onToken }) },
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
 * The AssignmentExpression whose first token is the next one from `i` (`RunEntry`), or null when a comment there is not
 * closed. The same reading as in tools/lean-packages/00-front-05.js.
 * @param {string} text
 * @param {number} i
 * @param {boolean} ts
 */
function readRun(text, i, ts) {
  /** @type {Map<number, [number, number]>} the consumed tokens; the last reading of a position counts */
  const seen = new Map();
  const p = parserAt(text, i, ts, (t) => seen.set(t.start, [t.start, t.end]));
  p.start = -1;
  /** @type {any} */
  let node = null;
  /** @type {number | null} */
  let error = null;
  try {
    p.nextToken();
    node = p.parseMaybeAssign();
  } catch (e) {
    error = position(e);
  }
  const lexical = error !== null && p.lexing;
  const limit = node ? node.end : lexical ? /** @type {number} */ (error) : p.start;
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
  if (p.start < 0 && !tokens.length) return null;
  return {
    start: tokens[0]?.[0] ?? p.start,
    tokens,
    next: !lexical && p.start < p.end ? [p.start, p.end] : null,
    invalid: lexical ? error : null,
    node: node && nodeOf(node),
    error: lexical ? null : error,
  };
}

/**
 * The end of what `read` parses from the token at `i` on, or null. When the parser fails, the text before the failure is
 * tried on its own, because it reads one token more than the construct.
 * @param {any} P
 * @param {string} text
 * @param {number} i
 * @param {(p: any) => void} read
 */
function endOf(P, text, i, read) {
  const attempt = (/** @type {string} */ t) => {
    const p = new P(OPTIONS, t, i);
    p.nextToken();
    if (p.start !== i) return null;
    read(p);
    return { end: p.lastTokEnd, early: p.early ?? [] };
  };
  try {
    return attempt(text);
  } catch (e) {
    try {
      return attempt(text.slice(0, position(e)));
    } catch (e) {
      position(e);
      return null;
    }
  }
}

/** The names of a binding pattern. @param {any} n @returns {string[]} */
function names(n) {
  if (!n) return [];
  if (n.type === "Identifier") return [n.name];
  if (n.type === "ObjectPattern")
    return n.properties.flatMap((/** @type {any} */ p) => names(p.value ?? p.argument));
  if (n.type === "ArrayPattern") return n.elements.flatMap(names);
  if (n.type === "RestElement") return names(n.argument);
  if (n.type === "AssignmentPattern") return names(n.left);
  throw new Error(n.type);
}

/** The names that a statement at the top level of a module declares. @param {any} s @returns {string[]} */
function declaredBy(s) {
  if (s.type === "VariableDeclaration")
    return s.declarations.flatMap((/** @type {any} */ d) => names(d.id));
  if (s.type === "FunctionDeclaration" || s.type === "ClassDeclaration") return names(s.id);
  if (s.type === "ImportDeclaration")
    return s.specifiers.map((/** @type {any} */ x) => x.local.name);
  if (s.type.startsWith("Export") && s.declaration?.type.endsWith("Declaration"))
    return declaredBy(s.declaration);
  return [];
}

/**
 * The tokens of a module in the form of the model: a template literal is read in parts, up to `${` or the closing
 * quotation mark.
 * @param {Array<{ start: number, end: number, label: string }>} tokens
 */
function moduleTokens(tokens) {
  /** @type {Array<[number, number]>} */
  const out = [];
  /** @type {boolean[]} */
  const frames = [];
  let part = -1;
  for (const { start, end, label } of tokens) {
    if (part >= 0) {
      if (label !== "`" && label !== "${") continue;
      out.push([part, end]);
      part = -1;
      if (label === "${") frames.push(true);
    } else if (label === "`") part = start;
    else if (label === "}" && frames.pop()) part = start;
    else {
      if (label === "{") frames.push(false);
      out.push([start, end]);
    }
  }
  return out;
}

/**
 * The content of a script whose text begins at `c` and ends at `k` (`ScriptTable`), and whether the parser accepts it with all
 * early errors.
 * @param {string} text
 * @param {number} c
 * @param {number} k
 * @param {boolean} ts
 */
function scriptTable(text, c, k, ts) {
  /** @type {Map<number, { start: number, end: number, label: string }>} */
  const seen = new Map();
  const P = /** @type {any} */ (ts ? TSEarly : JSEarly);
  // as in the reference, the text before the script is there as white space
  const p = new P(
    {
      ...OPTIONS,
      onToken: (/** @type {any} */ t) =>
        seen.set(t.start, { start: t.start, end: t.end, label: t.type.label }),
    },
    text.slice(0, c).replace(/[^\n]/g, " ") + text.slice(c, k),
  );
  /** @type {any} */
  let program = null;
  try {
    program = p.parse();
  } catch (e) {
    position(e);
    if (p.start < p.end) seen.set(p.start, { start: p.start, end: p.end, label: p.type.label });
  }
  const tokens = [...seen.values()]
    .filter((t) => t.start < t.end)
    .sort((a, b) => a.start - b.start);
  /** @type {string[]} */
  const early = p.early ?? [];
  const body = program?.body ?? [];
  return {
    table: {
      stop: k,
      ends: tokens.map((t) => [t.start, t.end]),
      tokens: program && moduleTokens(tokens),
      declared: body.flatMap(declaredBy),
      exported: body
        .filter((/** @type {any} */ s) => s.type === "ExportNamedDeclaration" && !s.source)
        .flatMap((/** @type {any} */ s) => s.specifiers.map((/** @type {any} */ x) => x.local.name)),
      error: early.some((m) => !/^Export '.*' is not defined$/.test(m)),
    },
    isModule: program !== null && early.length === 0,
  };
}

/** The positions at which the content of a `script` or `style` element begins. @param {string} text @param {string} name */
const contents = (text, name) =>
  [...text.matchAll(new RegExp(`<${name}[^>]*>`, "g"))].map((m) => m.index + m[0].length);
/** The positions of the signatures of snippet blocks. @param {string} text */
const signatures = (text) =>
  [...text.matchAll(/#snippet\s+\w+\s*/g)].map((m) => m.index + m[0].length);
/** The end of a script whose content begins at `c`. @param {string} text @param {number} c */
const scriptStop = (text, c) => c + text.slice(c).search(/<\/script\s*>/);

/**
 * The tables of one parser (`PartsTable`).
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 */
function partsTable(text, ts) {
  const P = ts ? TSParser : JSParser;
  const Early = ts ? TSEarly : JSEarly;
  /** @type {Map<number, any>} */
  const runs = new Map();
  /** @type {Record<string, Array<[number, number]>>} */
  const t = {
    bindingIdentifiers: [],
    propertyNames: [],
    annotations: [],
    typeParameters: [],
    parametersErrors: [],
    declarationErrors: [],
    failures: [],
  };
  /** @type {number[]} */
  const otherStatements = [];
  /** @param {string} table @param {number} i @param {(p: any) => void} read */
  const leaf = (table, i, read) => {
    // a name is one token, so that nothing after it is read
    let end;
    try {
      const p = parserAt(text, i, ts);
      p.nextToken();
      end = p.end;
    } catch (e) {
      position(e);
      return;
    }
    const r = endOf(P, text.slice(0, end), i, read);
    if (r?.end === end) t[table].push([i, end]);
  };
  for (let i = 0; i < text.length; i++) {
    if (isWhitespace(text.charCodeAt(i))) continue;
    if (!text.startsWith("//", i) && !text.startsWith("/*", i)) {
      for (let k = i; ; ) {
        const r = readRun(text, k, ts);
        if (!r || runs.has(r.start)) break;
        runs.set(r.start, r);
        if (!r.node || !r.next || text[r.next[0]] !== ",") break;
        k = r.next[1];
      }
    }
    if (/[A-Za-z_$\\]/.test(text[i]))
      leaf("bindingIdentifiers", i, (p) => p.checkLValSimple(p.parseIdent(), 2));
    if (/[\w$\\"'.]/.test(text[i]))
      leaf("propertyNames", i, (p) => p.parsePropertyName(p.startNode()));
    if (ts && /[?!:]/.test(text[i])) {
      const r = endOf(P, text, i, (p) => {
        if (text[i] !== ":") p.next();
        if (text[p.start] === ":") p.tsParseTypeAnnotation();
      });
      if (r) t.annotations.push([i, r.end]);
    }
    if (ts && text[i] === "<") {
      const r = endOf(P, text, i, (p) => p.tsParseTypeParameters(p.tsParseConstModifier));
      if (r) t.typeParameters.push([i, r.end]);
    }
    if (text[i] === "(") {
      const r = endOf(Early, text, i, (p) => {
        const node = p.startNode();
        p.parseFunctionParams(node);
        p.checkParams(node, false);
      });
      if (r?.early.length) t.parametersErrors.push([i + 1, r.end]);
    }
    if (/^(?:let|const|type)\b/.test(text.slice(i))) {
      const statement = (/** @type {any} */ C) => {
        const p = new C(OPTIONS, text, i);
        p.nextToken();
        return { s: p.parseStatement(null, true, Object.create(null)), early: p.early ?? [] };
      };
      try {
        const { s, early } = statement(Early);
        if (s.type !== "VariableDeclaration" && s.type !== "ExpressionStatement") otherStatements.push(i);
        else if (early.length) t.declarationErrors.push([i, s.end]);
      } catch (e) {
        position(e);
      }
      try {
        statement(P);
      } catch (e) {
        t.failures.push([i, position(e)]);
      }
    }
  }
  return {
    texts: [{ text, runs: [...runs.values()] }],
    ...t,
    otherStatements,
    scripts: contents(text, "script")
      .filter((c) => scriptStop(text, c) >= c)
      .map((c) => scriptTable(text, c, scriptStop(text, c), ts).table),
  };
}

/** The text around a match, with which it is parsed. @type {Record<string, [string, string]>} */
const AROUND = {
  expression: ["(", "\n)"],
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
  // the match is accepted, so that the only early error can be that of an undeclared export
  const program = /** @type {any} */ (TSEarly).parse(
    " ".repeat(start - before.length) + before + text.slice(start, stop) + after,
    OPTIONS,
  );
  /** @type {Array<[number, number]>} */
  const nodes = [];
  (function walk(/** @type {any} */ n) {
    if (n.type.startsWith("TS")) nodes.push([n.start, n.end]);
    children(n).forEach(walk);
  })(program);
  return nodes;
}

/** The input of `parts-note` for a source text. @param {string} source */
function partsItem(source) {
  if (/[^\0-\x7f]/.test(source))
    throw new Error("the source texts of this script are ASCII");
  const { text, ts } = preprocess(source);
  const item = astItem(source);
  /** @type {Array<{ ext: string, start: number }>} */
  const queries = [];
  for (let i = 0; i < text.length; i++)
    if (!isWhitespace(text.charCodeAt(i))) queries.push({ ext: "expression", start: i });
  for (const i of signatures(text)) queries.push({ ext: "snippetParameters", start: i });
  for (const m of text.matchAll(/\b(?:let|const|type)\b/g))
    queries.push({ ext: "lexicalDeclaration", start: m.index });
  for (const i of contents(text, "script")) queries.push({ ext: "program", start: i });
  for (const i of contents(text, "style")) queries.push({ ext: "styleSheet", start: i });
  return {
    source,
    ts,
    externals: item.externals.filter((/** @type {any} */ e) => /^unicode/.test(e.external)),
    module: partsTable(text, ts),
    moduleTs: partsTable(text, true),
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

const TS = `<script lang="ts"></script>\n\n`;
const E = "notation.external.";
const ARROW = E + "snippet-parameters.arrow";
const TYPES = E + "snippet-parameters.type-parameters";
const MATCH = E + "lexical-declaration.match";
const TYPE = E + "lexical-declaration.type-expression";
const END = E + "program.end-tag";
const HASHBANG = E + "program.no-hashbang";
const EXPORT = E + "program.undeclared-export";
const SHEET = E + "style-sheet.first-complete";

/**
 * [name, requirement, description, source, result]. The result is null: the source text is accepted, and the test checks
 * the HTML; or the code of the syntax error; or `{ later }`: the model accepts the syntax, and an early error of another clause
 * rejects the source text with the code `later`; or `{ compiles }`: the test checks only that it is accepted, because the
 * HTML does not follow from the clause.
 * @type {Array<[string, string, string, string, string | null | { later: string } | { compiles: true }]>}
 */
const CASES = [
  ["arrow-defaults", ARROW, "Default values: a call, an arrow function, a comma expression in parentheses, and an earlier parameter", "{#snippet f(a = [1, 2].join('-'), b = (x, y = 2) => x + y, c = (0, a), d = `${a}!`)}<p>{a} {b(1)} {c} {d}</p>{/snippet}{@render f()}{@render f(3, () => 4)}", null],
  ["arrow-patterns", ARROW, "Object and array patterns, nested, with default values, rest elements and a computed key", "{#snippet f({ a, b: [c = 5, , ...d], ['e' + 1]: e = a, ...g }, [h, { i } = { i: 7 }] = [6])}<p>{a} {c} {d.length} {e} {g.z} {h} {i}</p>{/snippet}{@render f({ a: 1, b: [undefined, 2, 3, 4], z: 9 })}{@render f({ a: 1, b: [2], e1: 3 }, [4, { i: 5 }])}", null],
  ["arrow-layout", ARROW, "No parameter, white space and line feeds between the tokens, and a comma after the last parameter", "{#snippet f ( )}a{/snippet}{#snippet g(\n\ta\n\t,\n\tb = 2 ,\n)}{a}{b}{/snippet}{@render f()}{@render g(1)}", null],
  ["arrow-rest", ARROW, "A rest parameter is one of an arrow function, which the snippet block then rejects", "{#snippet f(a, ...b)}{a}{b}{/snippet}", { later: "snippet_invalid_rest_parameter" }],
  ["arrow-rest-middle", ARROW, "A parameter follows a rest parameter", "{#snippet f(...a, b)}{/snippet}", "js_parse_error"],
  ["arrow-missing-comma", ARROW, "Two names without a comma between them", "{#snippet f(a b)}{/snippet}", "js_parse_error"],
  ["arrow-elision", ARROW, "A comma without a parameter before it", "{#snippet f(, a)}{/snippet}", "js_parse_error"],
  ["arrow-member", ARROW, "A member expression is no parameter, although a call can have it", "{#snippet f(a.b)}{/snippet}", "js_parse_error"],
  ["arrow-default-missing", ARROW, "The default value is absent", "{#snippet f(a = )}{/snippet}", "js_parse_error"],
  ["arrow-duplicate", ARROW, "Two parameters with one name are an early error of an arrow function", "{#snippet f(a, { a })}{/snippet}", "js_parse_error"],
  ["types-list", TYPES, "Several type parameters, with a constraint, a default type and nested brackets", TS + "{#snippet f<T, U extends Array<T> = T[]>(a: T, { b }: { b: U }, c?: Map<T, U>)}<p>{a} {b.length} {typeof c}</p>{/snippet}{@render f(1, { b: [2, 3] })}", null],
  ["types-arrow", TYPES, "The > of => in a constraint and in a default type does not close the type parameters", TS + "{#snippet f<T extends () => void, U = (a: T) => void>(a: T, b: number = 2)}<p>{typeof a} {b}</p>{/snippet}{@render f(() => {})}", null],
  ["types-literal", TYPES, "A > in a string literal type does not close the type parameters", TS + "{#snippet f <T extends '>' | \">(\"> (a: T)}<p>{a}</p>{/snippet}{@render f('>')}", null],
  ["types-modifier", TYPES, "The modifier const, and a comma after the last type parameter", TS + "{#snippet f<const T, U,>\n(a: T, b?: U)}<p>{a}{typeof b}</p>{/snippet}{@render f(1)}", null],
  ["types-two-names", TYPES, "Two names without a comma between them are no type parameter list", TS + "{#snippet f<T U>(a: T)}{/snippet}", "js_parse_error"],
  ["types-empty", TYPES, "An empty type parameter list", TS + "{#snippet f<>(a)}{/snippet}", "js_parse_error"],
  ["types-default-missing", TYPES, "The default type is absent", TS + "{#snippet f<T = >(a: T)}{/snippet}", "js_parse_error"],
  ["types-arrow-unclosed", TYPES, "The > of => is the only one, so that the type parameters are not closed", TS + "{#snippet f<T =>(a)}{/snippet}", "unexpected_eof"],
  ["match-forms", MATCH, "let and const, with and without a ;, with white space, and with no initializer", "{let a = 1}{ const b = 2 ; }{let c}{let d;}<p>{a}{b}{typeof c}{typeof d}</p>", null],
  ["match-line", MATCH, "A line feed ends the declaration, also in the middle of comments before a ;", "{let a = 1\n}{const b = 2 // }\n /* } */ ;}{let c\n\n}{let d = 4\n;\n}<p>{a}{b}{typeof c}{d}</p>", null],
  ["match-declarators", MATCH, "Several declarators, with patterns, commas in the initializers and a declarator without an initializer", "{let a = 1, { b, c: [d = 3] } = { b: 2, c: [] }, e, f = [4, 5].map((x, y) => x + y);}<p>{a}{b}{d}{typeof e}{f.join()}</p>", null],
  ["match-types", MATCH, "Type annotations in declarators", TS + "{let a: number = 1, b: string | undefined, [c]: [d: number] = [3];}<p>{a}{typeof b}{c}</p>", null],
  ["match-const-missing", MATCH, "A const declarator without an initializer", "{const a = 1, b}", "js_parse_error"],
  ["match-pattern-missing", MATCH, "A pattern without an initializer", "{let { a }}", "js_parse_error"],
  ["match-comment", MATCH, "Without a ;, a comment after the last declarator is not part of the declaration", "{let a = 1 /* b */}", "expected_token"],
  ["match-same-line", MATCH, "Without a line terminator, no semicolon is inserted between two tokens", "{let a = 1 b}", "js_parse_error"],
  ["match-next-line", MATCH, "The inserted semicolon ends the declaration, and the tag has to end there", "{let a = 1\nb}", "expected_token"],
  ["match-after", MATCH, "A statement after the ; is not part of the declaration", "{let a = 1; a}", "expected_token"],
  ["match-duplicate", MATCH, "One name in two declarators", "{let a = 1, [a] = [2]}", "js_parse_error"],
  ["type-assignment", TYPE, "An assignment to type is an expression tag, also with a comment and a line feed", "<script>\n\tlet type = 0;\n</script>\n\n<p>{type = 1}{ type /* } */\n= type + 1}</p>", null],
  ["type-expressions", TYPE, "Other expressions that begin with type: a name alone, an operator, a member, a call and a comma expression", "<script>\n\tlet type = (x) => x;\n\ttype.a = 3;\n</script>\n\n<p>{typeof type}{type.a}{type (4)}{type ? 5 : 6}{type, 7}{type\n}</p>", null],
  ["type-assignment-ts", TYPE, "An assignment to type with TypeScript", "<script lang=\"ts\">\n\tlet type: any = 0;\n</script>\n\n<p>{type = 1}{type as number}</p>", null],
  ["type-semicolon", TYPE, "The assignment with a ; is an expression statement: the tag is no declaration tag, and an expression tag has no ;", "{type = 1;}", "expected_token"],
  ["type-line", TYPE, "The inserted semicolon ends the expression statement, and the expression tag has to end there", "{type = 1\nb}", "expected_token"],
  ["type-line-ts", TYPE, "With TypeScript, type before a line terminator and a name is an expression statement, and no type alias", TS + "{type\nT = 1}", "expected_token"],
  ["type-alias", TYPE, "Near miss: without TypeScript, a type alias is no statement", "{type T = 1}", "js_parse_error"],
  ["end-string", END, "An end tag in a string literal, with a line feed before the >", "<script>\n\tlet a = '</script\n\t>';\n</script>", "js_parse_error"],
  ["end-template", END, "An end tag in a template literal, after a substitution", "<script>\n\tlet a = `${1} </script>`;\n</script>", "js_parse_error"],
  ["end-template-text", END, "An end tag in a template literal without a substitution, in the module script after an element", "<p>a</p>\n<script module>\n\tlet a = `b\n</script>`;\n</script>", "js_parse_error"],
  ["end-comment", END, "An end tag in a block comment", "<script>\n\tlet a = 1; /* </script > */\n</script>", "js_parse_error"],
  ["end-line-comment", END, "In a line comment the end tag ends the script, whose content is then complete", "<script>\n\tlet a = 1; // </script>{a}<p>b</p>", null],
  ["end-near", END, "</script before another code point, and an escaped /, do not end the script", "<script>\n\tlet a = '</scripts><\\/script>'.length + `</script`.length; /* </script/> */\n</script\n\n\t><p>{a}</p>", null],
  ["end-space", END, "A vertical tab, a form feed, a tab and a line feed before the > of the end tag", "<script>\n\tlet a = 1;\n</script\v\f\t\n >{a}", null],
  ["hashbang", HASHBANG, "A hashbang comment at the start of the instance script, with a program after it", "<script>#!/usr/bin/env node\n\tlet a = 1;\n</script>", "js_parse_error"],
  ["hashbang-module", HASHBANG, "A hashbang comment is the whole content of the module script", "<script module>#!</script>", "js_parse_error"],
  ["hashbang-ts", HASHBANG, "A hashbang comment in a TypeScript script after an element", "<p>a</p>\n<script lang=\"ts\">#!node\n\tlet a: number = 1;\n</script>", "js_parse_error"],
  ["hashbang-comment", HASHBANG, "Near miss: #! in a comment and in a string", "<script>//#!\n\tlet a = '#!'.length;</script><p>{a}</p>", null],
  ["export-module", EXPORT, "The module script exports a name that it does not declare, before and after other statements", "<script module>\n\texport { x as y };\n\tlet z = 1;\n\texport { z };\n</script>", { later: "export_undefined" }],
  ["export-instance", EXPORT, "The instance script exports a name that only the module script declares: the component is accepted", "<script module>\n\tlet x = 1;\n</script>\n\n<script>\n\texport { x };\n</script>\n\n<p>{x}</p>", { compiles: true }],
  ["export-invalid", EXPORT, "Near miss: an export clause that is no export clause", "<script module>\n\texport { x y };\n</script>", "js_parse_error"],
  ["export-duplicate", EXPORT, "Near miss: other early errors of an undeclared export apply, as for a name that is exported twice", "<script module>\n\texport { x, y as x };\n</script>", "js_parse_error"],
  ["sheet-inside", SHEET, "</style in a comment, a string, a URL, a block, a prelude and an at-rule does not end the style sheet", "<p>a</p>\n\n<style>\n\t/* </style> */\n\tb::before { content: '</style>'; background: url(</style>); /* </style> */ }\n\tb[title=\"</style>\"] { color: red; }\n\t@media print { /* </style> */ i { color: red; } /* </style> */ }\n</style>\n\n<p>b</p>", null],
  ["sheet-first", SHEET, "The first complete style sheet ends the element, and a later </style is content of the component", "<style>i { color: red; }</style><p>a /* {'</style>'} */</p>", null],
  ["sheet-lookahead", SHEET, "The lookahead of a block item closes a comment after the end tag: the style sheet ends at the </style, before which the content is not complete", "<p>a</p>\n\n<style>i{color/*b: red;}</style>*/;", null],
  ["sheet-block", SHEET, "The only </style is in a block, so that no style sheet is complete", "<style>i { color: red; </style><p>a</p>", "unexpected_eof"],
  ["sheet-empty", SHEET, "The empty style sheet is complete, also with white space in the end tag", "<style></style\n><p>a</p>", null],
];

const items = CASES.map(([, , , s]) => partsItem(s));
const outs = JSON.parse(
  execFileSync(BIN, ["parts-note"], {
    input: JSON.stringify({ items }),
    encoding: "utf8",
    maxBuffer: 1 << 28,
  }),
);

/** @type {string[]} */
const problems = [];

/**
 * The HTML that follows from what the model reads in an accepted source text.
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
  /** The end of the match of an external nonterminal. @param {string} ext @param {number} i @returns {number} */
  const stop = (ext, i) => {
    const e = at.get(`${ext}:${i}`)?.stop;
    if (typeof e !== "number") throw new Error(`no match of ${ext} at ${i} in ${text}`);
    return e;
  };
  /** The position after white space and `}`. @param {number} i */
  const close = (i) => {
    while (isWhitespace(text.charCodeAt(i))) i++;
    if (text[i] !== "}") throw new Error(`the tag does not end at ${i}: ${text}`);
    return i + 1;
  };
  let script = "";
  /**
   * Statements that write the HTML of the content from `i` on, up to the end of the block or of the text.
   * @param {number} i
   * @returns {{ js: string, i: number }}
   */
  const content = (i) => {
    let js = "";
    while (i < text.length && !text.startsWith("{/", i)) {
      const rest = text.slice(i);
      const element = /^<(script|style)[^>]*>/.exec(rest);
      const signature = /^\{#snippet\s+(\w+)\s*/.exec(rest);
      const tag = /^\{(@render)?\s*/.exec(rest);
      if (element) {
        const c = i + element[0].length;
        const k = stop(element[1] === "script" ? "program" : "styleSheet", c);
        if (element[1] === "script") script += text.slice(c, k) + "\n;";
        i = text.indexOf(">", k) + 1;
      } else if (signature) {
        const c = i + signature[0].length;
        const k = stop("snippetParameters", c);
        const body = content(close(k));
        js += `const ${signature[1]} = ${text.slice(c, k)} => { let out = "";\n${body.js}return out; };\n`;
        i = body.i + "{/snippet}".length;
      } else if (tag) {
        const c = i + tag[0].length;
        const declaration = at.get(`lexicalDeclaration:${c}`)?.stop;
        if (declaration) {
          js += text.slice(c, declaration) + "\n;";
          i = close(declaration);
        } else {
          const { start, stop: end } = at.get(`expression:${c}`).node;
          const value = `((${text.slice(start, end)}\n) ?? "")`;
          js += `out += ${tag[1] ? value : `escape(${value})`};\n`;
          i = close(stop("expression", c));
        }
      } else {
        js += `out += ${JSON.stringify(text[i++])};\n`;
      }
    }
    return { js, i };
  };
  const { js } = content(0);
  const program = `const escape = (value) => String(value).replace(/&/g, "&amp;").replace(/</g, "&lt;");\n${script}{ let out = "";\n${js}globalThis.__html = out; }`;
  new Function(stripTypes(program, "expected.ts"))();
  return /** @type {any} */ (globalThis).__html.trim();
}

const header = `// Generated by tools/lean-packages/00-front-06.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front06*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, [name, requirement, description, source, result]] of CASES.entries()) {
  const o = outs[i];
  const { text, ts } = preprocess(source);
  for (const [k, { ext, start }] of items[i].queries.entries()) {
    const got = o.answers[k];
    const ctx = { source: text, ts, lfOnly: true, error: null };
    // the model and grammar/externals.js agree at every position
    const end = externals[ext[0].toUpperCase() + ext.slice(1)].match(ctx, start);
    if ((got.stop ?? -1) !== end)
      problems.push(
        `${name}: ${ext} at ${start} (${JSON.stringify(text.slice(start, start + 20))}): model ${got.stop}, grammar/externals.js ${end}`,
      );
    if (ext === "program" && end >= 0 && got.isModule !== scriptTable(text, start, end, ts).isModule)
      problems.push(`${name}: the parser does not agree that isModule is ${got.isModule}`);
  }
  const code = typeof result === "string" ? result : null;
  if ((o.code ?? null) !== code) {
    problems.push(
      `${name}: the model ${o.ok ? "accepts" : `rejects (${o.code})`} the source text, the case expects ${code ?? "acceptance"}`,
    );
    continue;
  }
  const rejected = typeof result === "string" ? result : result && "later" in result && result.later;
  const expect = result && typeof result === "object" && "compiles" in result
    ? "kind: 'compile'"
    : rejected
    ? `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(rejected)} }`
    : `kind: 'ssr',\n\thtml: ${JSON.stringify(render(source, items[i], o))}`;
  files.set(`${name}/main.svelte`, source);
  files.set(
    `${name}/test.js`,
    `${header}
export default defineTest({
	spec: ${JSON.stringify([requirement])},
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
