#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-04) for the codes of
 * sec-grammar-notation-syntax-errors, sec-identifier-syntax-errors and sec-external-nonterminals from the Lean model of
 * the syntax (formal/lean/SvelteSyntax, Pkg00Front04*.lean, Annex D.4).
 *
 * `svelte-model syntax-note` gives the code of the syntax error of a source text, with the second match with [TS] true
 * (notation.syntax-error.ts-retry); `note_setting` and `command_code` carry the theorems of the package over to it. This
 * script supplies what the model takes as given: for [TS] of the source text and for [TS] true, the results of the
 * ECMAScript and TypeScript parsers for statements, type parameter lists and parameter lists, the answers of the other
 * external nonterminals (tools/lean-syntax/front.js), and the source ranges of the TypeScript syntax in each match of an
 * external nonterminal with [TS] true. The model stops when they are not those of an ECMAScript parser (`regular`),
 * and when a clause of chapter 02 gives another code (`agrees`).
 *
 * Each case states the code that it expects, or that the source text is accepted (a near miss); a model that gives
 * another result stops the script.
 *
 *   node tools/lean-packages/00-front-04.js [--check]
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
const OUT = path.join(ROOT, "tests/suite/90-formal-pkg-00-front-04");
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

/**
 * The text that is parsed for one match of an external nonterminal, with the match at its own offset.
 * @type {Record<string, (text: string) => [string, string]>} the text before and after the match
 */
const AROUND = {
  expression: () => ["(", "\n)"],
  eachBlockExpression: () => ["(", "\n)"],
  pattern: () => ["(", "\n) => 0"],
  snippetParameters: () => ["", " => 0"],
  lexicalDeclaration: () => ["", ""],
  program: () => ["", ""],
};

/**
 * The source ranges of the nodes of the TypeScript extension in the text of one match with [TS] true
 * (sec-grammar-notation-ts-retry).
 * @param {string} text the preprocessed source text
 * @param {{ external: string, start: number, stop: number }} match
 */
function typescriptNodes(text, { external, start, stop }) {
  const [before, after] = AROUND[external](text);
  const P = /** @type {any} */ (TSParser);
  const program = P.parse(
    " ".repeat(start - before.length) +
      before +
      text.slice(start, stop) +
      after,
    { sourceType: "module", ecmaVersion: 16, locations: true },
  );
  /** @type {Array<[number, number]>} */
  const nodes = [];
  (function walk(/** @type {any} */ n) {
    if (Array.isArray(n)) return n.forEach(walk);
    if (!n || typeof n !== "object") return;
    if (typeof n.type === "string") {
      if (
        n.type.startsWith("TS") ||
        n.importKind === "type" ||
        n.exportKind === "type"
      )
        nodes.push([n.start, n.end]);
    }
    for (const [k, v] of Object.entries(n)) if (k !== "loc") walk(v);
  })(program);
  return nodes;
}

/** The input of `syntax-note` for a source text. @param {string} source */
function noteItem(source) {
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
    item: {
      source,
      ts,
      externals: others(item.externals),
      ...(item.externalsTs && { externalsTs: others(item.externalsTs) }),
      parser: parserTable(text, ts),
      parserTs: parserTable(text, true),
    },
    typed: (item.externalsTs ?? [])
      .filter((/** @type {any} */ e) => e.stop !== null && AROUND[e.external])
      .map((/** @type {any} */ e) => ({
        ext: e.external,
        start: e.start,
        end: e.stop,
        nodes: typescriptNodes(text, e),
      })),
  };
}

const TS = `<script lang="ts">\n\tlet x = 1;\n</script>\n\n`;
const N = "notation.";
const TOKEN = N + "syntax-error.expected-token";
const PARSE = N + "syntax-error.js-parse-error";
const SPACE = N + "syntax-error.expected-whitespace";
const RETRY = N + "syntax-error.ts-retry";
const IDENT = N + "identifier.error-expected";
const RESERVED = N + "identifier.error-reserved";
const STRING = N + "external.bracket-matching.unterminated-string";
const PATTERN = N + "external.pattern.error-expected";
const BRACKET = N + "external.pattern.error-bracket";
const OPEN = N + "external.pattern.error-unterminated";
const COUNT = N + "external.snippet-parameters.no-strings";
const TYPES = N + "external.snippet-parameters.no-ts-type-parameters";
const EOF = N + "external.lexical-declaration.eof";
const DECL = N + "external.lexical-declaration.error";

/**
 * [name, requirements, description, source, code (null when the source text is accepted)].
 * @type {Array<[string, string[], string, string, string | null]>}
 */
const CASES = [
  [
    "token-key",
    [TOKEN],
    "The ) that ends the key of an each block is absent",
    "{#each [1] as n (n}{n}{/each}",
    "expected_token",
  ],
  [
    "token-key-end",
    [TOKEN],
    "The source text ends where the ) of the key of an each block is required",
    "<p>{#each [1] as n, i (n + i ",
    "expected_token",
  ],
  [
    "token-key-brace",
    [TOKEN],
    "Text follows the key of an each block",
    "{#each [1] as n (n) n}{/each}",
    "expected_token",
  ],
  [
    "token-each",
    [TOKEN],
    "Text follows the index of an each block, inside a key block",
    "{#key 1}{#each [1] as n, i j}{/each}{/key}",
    "expected_token",
  ],
  [
    "token-await",
    [TOKEN],
    "Text follows the value of an await block",
    "{#await 1 then n n}{/await}",
    "expected_token",
  ],
  [
    "token-if",
    [TOKEN],
    "Text follows the test of an if block",
    "{#if true x}{/if}",
    "expected_token",
  ],
  [
    "token-close",
    [TOKEN],
    "Text follows the name in a closing tag",
    "{#if true}a{/if x}",
    "expected_token",
  ],
  [
    "token-snippet",
    [TOKEN],
    "Text follows the parameter list of a snippet block",
    "{#snippet f() x}{/snippet}",
    "expected_token",
  ],
  [
    "token-expression",
    [TOKEN],
    "Two expressions in an expression tag",
    "<b>{ 1 2 }</b>",
    "expected_token",
  ],
  [
    "token-expression-end",
    [TOKEN],
    "The source text ends after the expression of an expression tag",
    "{#if true}{1 ",
    "expected_token",
  ],
  [
    "token-attribute",
    [TOKEN],
    "Two expressions in the expression of an attribute",
    "<p title={1 2}></p>",
    "expected_token",
  ],
  [
    "token-comment",
    [TOKEN],
    "A comment that is not closed, after a comment that is",
    "<!-- a --><p><!-- b -- ></p>",
    "expected_token",
  ],
  [
    "token-accepted",
    [TOKEN],
    "Near miss: the literals of the other cases are there, after white space",
    "{#key 1 }{#each [1] as n, i (n + i ) }{n}{/each }{/key }{#snippet f() }{/snippet }<!-- b -- --><p title={1 }>{ 1 }</p>",
    null,
  ],
  [
    "parse-pattern",
    [PARSE],
    "A context pattern with closed brackets that is not a binding pattern",
    "{#each [[1]] as [a b]}{a}{/each}",
    "js_parse_error",
  ],
  [
    "parse-pattern-value",
    [PARSE],
    "The value pattern of an await block is an object literal, not a binding pattern",
    "{#await {} then { a: 1 }}{/await}",
    "js_parse_error",
  ],
  [
    "parse-parameters",
    [PARSE],
    "A parameter list that is closed and is not one",
    "<p>{#snippet f(a, (b))}{/snippet}</p>",
    "js_parse_error",
  ],
  [
    "parse-program",
    [PARSE],
    "The contents of a script element are not a module",
    "<script>\n\tlet = = 1;\n</script>",
    "js_parse_error",
  ],
  [
    "parse-program-module",
    [PARSE],
    "The contents of a module script are not closed, before an instance script",
    "<script module>\n\tfunction f() {\n</script>\n\n<script>\n\tlet x = 1;\n</script>",
    "js_parse_error",
  ],
  [
    "parse-expression",
    [PARSE],
    "An expression that is incomplete at the end of an expression tag",
    "{1 +}",
    "js_parse_error",
  ],
  [
    "parse-expression-attribute",
    [PARSE],
    "An expression that begins with ) in an attribute",
    "<p title={)}></p>",
    "js_parse_error",
  ],
  [
    "parse-expression-else-if",
    [PARSE],
    "The test of an else-if clause is not an expression",
    "{#if true}{:else if /}{/if}",
    "js_parse_error",
  ],
  [
    "parse-expression-key",
    [PARSE],
    "The key of an each block is not an expression",
    "{#each [1] as n (*)}{/each}",
    "js_parse_error",
  ],
  [
    "space-key",
    [SPACE],
    "#key is directly followed by (",
    "{#key(1)}{/key}",
    "expected_whitespace",
  ],
  [
    "space-each-end",
    [SPACE],
    "The source text ends after #each",
    "<ul><li>{#each",
    "expected_whitespace",
  ],
  [
    "space-as",
    [SPACE],
    "as is directly followed by a pattern",
    "{#each [[1]] as[a]}{a}{/each}",
    "expected_whitespace",
  ],
  [
    "space-then",
    [SPACE],
    "then is directly followed by a pattern in the opening tag of an await block",
    "{#await [1] then[a]}{a}{/await}",
    "expected_whitespace",
  ],
  [
    "space-catch",
    [SPACE],
    ":catch is directly followed by a pattern, after a then clause",
    "{#await 1}{:then n}{n}{:catch{ message }}{message}{/await}",
    "expected_whitespace",
  ],
  [
    "space-accepted",
    [SPACE],
    "Near miss: one line feed or tab is white space, and then before } needs none",
    "{#key\n1}{/key}{#each\t[[1]]\tas\t[a]}{a}{/each}{#await 1}{:then}{:catch\n{ message }}{message}{/await}",
    null,
  ],
  [
    "retry-each",
    [RETRY],
    "The context of an each block has a type annotation",
    "{#each [1] as item: number}{item}{/each}",
    "js_parse_error",
  ],
  [
    "retry-snippet",
    [TYPES, RETRY],
    "The parameters after the type parameters contain a type annotation",
    "{#snippet f<T>(a: T)}{/snippet}",
    "js_parse_error",
  ],
  [
    "retry-snippet-types",
    [TYPES, RETRY],
    "Only the type parameters of a snippet block are TypeScript syntax, so that the code is unchanged",
    "{#snippet f<T>(a)}{/snippet}",
    "expected_token",
  ],
  [
    "retry-snippet-types-many",
    [TYPES, RETRY],
    "The type parameters have constraints and defaults with a > after =, inside an element",
    "<p>{#snippet f<T extends (a: string) => void, U = T[]> (a, b = 1)}{/snippet}</p>",
    "expected_token",
  ],
  [
    "retry-snippet-content",
    [TYPES, RETRY],
    "TypeScript syntax in the content of the snippet block counts",
    "{#snippet f<T>(a)}{a as T}{/snippet}",
    "js_parse_error",
  ],
  [
    "retry-snippet-default",
    [TYPES, RETRY],
    "TypeScript syntax in a default value of the parameters counts",
    "{#snippet f<T>(a = 1 as number)}{/snippet}",
    "js_parse_error",
  ],
  [
    "retry-later-error",
    [TYPES, RETRY],
    "The match with TypeScript syntax fails later, so that the code is unchanged",
    "{#snippet f<T>(a: T)}{/snippet}{#if}",
    "expected_token",
  ],
  [
    "retry-not-types",
    [TYPES],
    "The text after < is not a type parameter list, and the match with TypeScript syntax fails",
    "{#snippet f<1>(a)}{/snippet}",
    "expected_token",
  ],
  [
    "retry-expression",
    [RETRY],
    "A type assertion in an expression tag, after which } is absent",
    "{1 as number}",
    "js_parse_error",
  ],
  [
    "retry-if",
    [RETRY],
    "A non-null assertion in the test of an if block",
    "{#if [1]!}a{/if}",
    "js_parse_error",
  ],
  [
    "retry-typescript",
    [TYPES, RETRY],
    "Near miss: with [TS] true the same syntax is accepted",
    TS + "{#snippet f<T>(a: T)}{a}{/snippet}{#each [1] as item: number}{item as number}{/each}",
    null,
  ],
  [
    "identifier-digit",
    [IDENT],
    "The index of an each block begins with a digit",
    "{#each [1] as n, 1i}{/each}",
    "expected_identifier",
  ],
  [
    "identifier-escape",
    [IDENT],
    "The index of an each block begins with a Unicode escape sequence",
    "{#each [1] as n, \\u0061}{/each}",
    "expected_identifier",
  ],
  [
    "identifier-end",
    [IDENT],
    "The source text ends where the index of an each block is required",
    "{#each [1] as n, ",
    "expected_identifier",
  ],
  [
    "identifier-snippet",
    [IDENT],
    "The name of a snippet block begins with a hyphen",
    "{#if true}{#snippet -a()}{/snippet}{/if}",
    "expected_identifier",
  ],
  [
    "reserved-index",
    [RESERVED],
    "The index of an each block is a reserved word",
    "{#each [1] as n, new}{/each}",
    "unexpected_reserved_word",
  ],
  [
    "reserved-snippet",
    [RESERVED],
    "The name of a snippet block is a reserved word of strict mode",
    "{#snippet static()}{/snippet}",
    "unexpected_reserved_word",
  ],
  [
    "reserved-pattern",
    [RESERVED],
    "The context of an each block is a reserved word",
    "{#each [1] as this}{/each}",
    "unexpected_reserved_word",
  ],
  [
    "reserved-accepted",
    [RESERVED],
    "Near miss: names that begin with a reserved word, with $ or with _ are not reserved",
    "{#each [1] as newer, new_}{newer}{new_}{/each}{#snippet static1()}{/snippet}{#snippet _this()}{/snippet}",
    null,
  ],
  [
    "string-double",
    [STRING],
    "A string is not closed in a context pattern",
    "{#each [{}] as {a = \"x}{/each}",
    "unterminated_string_constant",
  ],
  [
    "string-single",
    [STRING],
    "A string is not closed in the value pattern of an await block, where the other quotation mark follows",
    "{#await [] then [a = 'x\"]}{/await}",
    "unterminated_string_constant",
  ],
  [
    "string-template",
    [STRING],
    "A template literal is not closed in a context pattern",
    "{#each [{}] as {a = `x}{/each}",
    "unterminated_string_constant",
  ],
  [
    "string-escape",
    [STRING],
    "An escaped quotation mark does not close a string",
    "{#each [{}] as {a = \"x\\\"}}{/each}",
    "unterminated_string_constant",
  ],
  [
    "string-type-parameters",
    [STRING],
    "A string is not closed in the type parameters of a snippet block",
    TS + "{#snippet f<T extends \"a>(a: T)}{/snippet}",
    "unterminated_string_constant",
  ],
  [
    "string-accepted",
    [STRING],
    "Near miss: brackets and the other quotation marks in a string or template literal",
    "{#each [{}] as {a = \"x}'\", b = '`]', c = `\"}`}}{a}{b}{c}{/each}",
    null,
  ],
  [
    "pattern-digit",
    [PATTERN],
    "The context of an each block begins with a digit",
    "{#each [1] as 1}{/each}",
    "expected_pattern",
  ],
  [
    "pattern-string",
    [PATTERN],
    "The value of an await block begins with a quotation mark",
    "{#await 1 then \"a\"}{/await}",
    "expected_pattern",
  ],
  [
    "pattern-parenthesis",
    [PATTERN],
    "The value of a catch clause begins with (",
    "{#await 1}{:then n}{n}{:catch (e)}{/await}",
    "expected_pattern",
  ],
  [
    "bracket-square",
    [BRACKET],
    "A [ is closed by )",
    "{#each [[1]] as [a)}{/each}",
    "expected_token",
  ],
  [
    "bracket-curly",
    [BRACKET],
    "A { is closed by ]",
    "{#await {} then {a]}{/await}",
    "expected_token",
  ],
  [
    "bracket-nested",
    [BRACKET],
    "An inner bracket does not match, after a string with a bracket",
    "{#each [{}] as { a: [b = \")\"} }}{/each}",
    "expected_token",
  ],
  [
    "open-square",
    [OPEN],
    "A [ that is not closed",
    "{#each [[1]] as [a",
    "unexpected_eof",
  ],
  [
    "open-curly",
    [OPEN],
    "An outer { that is not closed, after an inner pair that is",
    "{#await {} then { a: [b], ",
    "unexpected_eof",
  ],
  [
    "open-nested",
    [OPEN],
    "The } of the tag closes the inner bracket, and the outer one is not closed",
    "{#each [[{}]] as [{ a }",
    "unexpected_eof",
  ],
  [
    "count-literals",
    [COUNT],
    "A parenthesis in a string is not counted",
    "{#snippet f(a = \")\")}{a}{/snippet}{#snippet g(a = \"(\")}{a}{/snippet}",
    null,
  ],
  [
    "count-comments",
    [COUNT],
    "A parenthesis in a comment, a template literal or a regular expression literal is not counted",
    "{#snippet f(a = `(` /* ) */, b = /[(]/)}{a}{b}{/snippet}",
    null,
  ],
  [
    "count-balanced",
    [COUNT],
    "Parentheses in literals that are balanced, and parentheses of the parameter list itself",
    "{#snippet f(a = \"()\", b = (1 + (2)))}{a}{b}{/snippet}",
    null,
  ],
  [
    "declaration-eof",
    [EOF],
    "The source text ends after the = of a declaration",
    "{let x = ",
    "unexpected_eof",
  ],
  [
    "declaration-eof-pattern",
    [EOF],
    "The source text ends inside the pattern of a declaration in an element",
    "<p>{const { a",
    "unexpected_eof",
  ],
  [
    "declaration-eof-expression",
    [EOF],
    "The source text ends inside the initializer of a second declarator",
    "{#if true}{let a = 1, b = (2",
    "unexpected_eof",
  ],
  [
    "declaration-error",
    [DECL],
    "The parser rejects the initializer",
    "{let x = )}",
    "js_parse_error",
  ],
  [
    "declaration-error-operator",
    [DECL],
    "The } of the tag is where the parser needs an operand",
    "{#if true}{const x = 1 +}{/if}",
    "js_parse_error",
  ],
  [
    "declaration-error-name",
    [DECL],
    "The parser rejects a number as the name of a declaration, before an incomplete one",
    "<p>{let 1 = 2}{let x = ",
    "js_parse_error",
  ],
  [
    "token-html",
    [TOKEN],
    "Two expressions in an html tag",
    "{@html 1 2}",
    "expected_token",
  ],
  [
    "token-render",
    [TOKEN],
    "Text follows the call of a render tag at the end of the source text",
    "{#snippet f()}{/snippet}<p>{@render f() x",
    "expected_token",
  ],
  [
    "token-render-end",
    [TOKEN],
    "The source text ends after the call of a render tag",
    "{#snippet f()}{/snippet}<p>{@render f() ",
    "expected_token",
  ],
  [
    "token-debug",
    [TOKEN],
    "Text follows the expression of a debug tag",
    "<script>\n\tlet x = 1;\n</script>\n\n{@debug x 1}",
    "expected_token",
  ],
  [
    "token-const-equals",
    [TOKEN],
    "The = of a const tag is absent",
    "{#if true}{@const x 1}{/if}",
    "expected_token",
  ],
  [
    "token-const",
    [TOKEN],
    "Text follows the initializer of a const tag",
    "{#if true}{@const x = 1 2}{/if}",
    "expected_token",
  ],
  [
    "token-declaration",
    [TOKEN],
    "A statement follows the declaration in a declaration tag",
    "<p>{let x = 1; 2}</p>",
    "expected_token",
  ],
  [
    "token-declaration-end",
    [TOKEN],
    "The source text ends after the declaration in a declaration tag",
    "{#if true}{const x = 1 ",
    "expected_token",
  ],
  [
    "token-else-if",
    [TOKEN],
    "Two expressions in an else-if clause",
    "{#if true}{:else if 1 2}{/if}",
    "expected_token",
  ],
  [
    "token-then-clause",
    [TOKEN],
    "Text follows the value of a then clause",
    "{#await 1}{:then a b}{/await}",
    "expected_token",
  ],
  [
    "token-catch-clause",
    [TOKEN],
    "Text follows the value of a catch clause",
    "{#await 1}{:catch a b}{/await}",
    "expected_token",
  ],
  [
    "token-else-end",
    [TOKEN],
    "The source text ends after :else",
    "{#if true}a{:else ",
    "expected_token",
  ],
  [
    "token-regexp",
    [TOKEN],
    "The expression ends in the regular expression literal /{/, so that {/ is not the start of a closing tag",
    "{#if true}{1 && /{/ 2}{/if}",
    "expected_token",
  ],
  [
    "token-comment-marker",
    [TOKEN],
    "The source text ends in a line comment that ends in {:else",
    "{#if true}{1 //{:else",
    "expected_token",
  ],
  [
    "token-comment-angle",
    [TOKEN],
    "The source text ends in a line comment that ends in <",
    "<b>{1 //<",
    "expected_token",
  ],
  [
    "token-attribute-end",
    [TOKEN],
    "The source text ends after the expression of an attribute",
    "<p title={1 ",
    "expected_token",
  ],
  [
    "token-attribute-quoted-end",
    [TOKEN],
    "The source text ends after an expression in a quoted attribute value",
    "<p title=\"a{1",
    "expected_token",
  ],
  [
    "token-spread-end",
    [TOKEN],
    "The source text ends after the expression of a spread attribute",
    "<p {...{}",
    "expected_token",
  ],
  [
    "token-shorthand-end",
    [TOKEN],
    "The source text ends after the name of a shorthand attribute",
    "<p {title",
    "expected_token",
  ],
  [
    "token-textarea-end",
    [TOKEN],
    "The source text ends after an expression in a textarea element",
    "<textarea>{1",
    "expected_token",
  ],
  [
    "parse-html",
    [PARSE],
    "An html tag without an expression",
    "{@html }",
    "js_parse_error",
  ],
  [
    "parse-render",
    [PARSE],
    "The expression of a render tag begins with )",
    "{#if true}{@render )}{/if}",
    "js_parse_error",
  ],
  [
    "parse-debug",
    [PARSE],
    "The expression of a debug tag begins with )",
    "{@debug )}",
    "js_parse_error",
  ],
  [
    "parse-const",
    [PARSE],
    "The initializer of a const tag is incomplete",
    "{#if true}{@const x = 1 +}{/if}",
    "js_parse_error",
  ],
  [
    "parse-attribute-end",
    [PARSE],
    "The source text ends where the expression of an attribute is required",
    "<p title={",
    "js_parse_error",
  ],
  [
    "parse-spread",
    [PARSE],
    "The expression of a spread attribute begins with )",
    "<p {...)}></p>",
    "js_parse_error",
  ],
  [
    "space-attach-end",
    [SPACE],
    "The source text ends after @attach",
    "<p {@attach",
    "expected_whitespace",
  ],
  [
    "space-attach",
    [SPACE],
    "@attach is directly followed by (",
    "<p {@attach(() => {})}></p>",
    "expected_whitespace",
  ],
  [
    "space-const",
    [SPACE],
    "@const is directly followed by a pattern",
    "{#if true}{@const{a} = {}}{/if}",
    "expected_whitespace",
  ],
  [
    "pattern-const",
    [PATTERN],
    "The pattern of a const tag begins with a digit",
    "{#if true}{@const 1 = 1}{/if}",
    "expected_pattern",
  ],
  [
    "bracket-const",
    [BRACKET],
    "A { is closed by ) in a const tag",
    "{#if true}{@const {a) = {}}{/if}",
    "expected_token",
  ],
  [
    "open-const",
    [OPEN],
    "A [ that is not closed in a const tag",
    "{#if true}{@const [a = 1",
    "unexpected_eof",
  ],
  [
    "string-const",
    [STRING],
    "A string is not closed in the pattern of a const tag",
    "{#if true}{@const [a = \"] = []}{/if}",
    "unterminated_string_constant",
  ],
  [
    "reserved-const",
    [RESERVED],
    "The pattern of a const tag is a reserved word",
    "{#if true}{@const new = 1}{/if}",
    "unexpected_reserved_word",
  ],
  [
    "reserved-shorthand",
    [RESERVED],
    "The name of a shorthand attribute is a reserved word",
    "<p {class}></p>",
    "unexpected_reserved_word",
  ],
];

const outs = JSON.parse(
  execFileSync(BIN, ["syntax-note"], {
    input: JSON.stringify({ items: CASES.map(([, , , s]) => noteItem(s)) }),
    encoding: "utf8",
    maxBuffer: 1 << 26,
  }),
);

const header = `// Generated by tools/lean-packages/00-front-04.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front04*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @type {string[]} */
const problems = [];
for (const [i, [name, spec, description, source, code]] of CASES.entries()) {
  const o = outs[i];
  if ((o.code ?? null) !== code) {
    problems.push(
      `${name}: the model ${o.ok ? "accepts" : `rejects (${o.code})`} the source text, the case expects ${code ?? "acceptance"}`,
    );
    continue;
  }
  const expect =
    code === null
      ? `kind: 'compile'`
      : `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(code)} }`;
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
