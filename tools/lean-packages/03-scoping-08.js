#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-08) for the syntax errors of the JavaScript in a
 * component (sec-typescript-syntax, sec-template-expressions-static, sec-assignments) from the Lean model of the syntax
 * (formal/lean/SvelteSyntax, Pkg03Scoping08*.lean, Annex D.4), and for TypeScript syntax in a Svelte module
 * (ts.module-file) from the command `module-source`.
 *
 * `svelte-model typescript-source` computes [TS] from the source text and gives the code of the syntax error. This
 * script supplies what the model takes as given, for the ECMAScript parser and for the TypeScript parser:
 *
 * - the answers of the external nonterminals by the grammar alone (`raw`): the parser of the reference with the early errors
 *   turned off (`tolerant`), so that it reads `delete x` and `f() = 1`;
 * - what the early errors speak about (`findings`): the constructs that a rule for strict mode code, module code or
 *   all code forbids, and every assignment, valid or not, with its operator and its target.
 *
 * Whether that is an error is decided by the model, not here. For a match of the parser with its early errors, this script checks
 * that no rule was reported.
 *
 * Each case states the code that it expects, or null when the source text is accepted (a near miss); a model that gives
 * another result stops the script. The values of `generics` give no warning by `generics_ignored`
 * (formal/lean/SvelteStatic/Pkg03Scoping08Generics.lean).
 *
 *   node tools/lean-packages/03-scoping-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { externals, preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';
import { astItem, BIN } from '../lean-syntax/front.js';
import { optValue } from '../lean-check/codes.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-03-scoping-08';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

// ---- the parser without its early errors ---------------------------------------------------------------
/** @type {Array<{ pos: number, rule: string }> | null} the reports of the tolerant parser */
let reports = null;

/**
 * The rule of the model for an error of the parser (`Rule`), 'assignment' for an error about the target of an assignment, which
 * the syntax tree shows, or null for an error of the grammar.
 * @param {string} message @param {string} input @param {number} pos
 */
function ruleOf(message, input, pos) {
	if (message === "'with' in strict mode") return 'withStatement';
	if (message === 'Octal literal in strict mode' || (message === 'Invalid number' && /^0\d/.test(input.slice(pos)))) return 'legacyOctal';
	if (message === 'Deleting local variable in strict mode') return 'deleteIdentifier';
	if (message === 'Argument name clash') return 'duplicateParameter';
	if (/^Binding (eval|arguments) in strict mode$/.test(message)) return 'restrictedBinding';
	if (/^The keyword '(implements|interface|let|package|private|protected|public|static|yield)' is reserved$/.test(message)) return 'reservedWord';
	if (/^(The keyword 'await' is reserved|Cannot use keyword 'await' outside an async function)$/.test(message)) return 'awaitIdentifier';
	if (/^Binding (implements|interface|let|package|private|protected|public|static|yield) in strict mode$/.test(message)) return 'reservedWord';
	if (message === 'Binding await in strict mode') return 'awaitIdentifier';
	if (/^Assigning to |^Optional chaining cannot appear in left-hand side|^Parenthesized pattern/.test(message)) return 'assignment';
	if (/has already been declared$|^Duplicate export |^Unsyntactic /.test(message)) return 'always';
	return null;
}

const prototype = /** @type {any} */ (JSParser.prototype);
for (const name of ['raise', 'raiseRecoverable']) {
	const raise = prototype[name];
	prototype[name] = function (/** @type {number} */ pos, /** @type {string} */ message) {
		const rule = reports && ruleOf(message, this.input, pos);
		if (!rule) return raise.call(this, pos, message);
		if (rule !== 'assignment') /** @type {any[]} */ (reports).push({ pos, rule });
	};
}

/**
 * Run `f` with the parsers without their early errors.
 * @template T @param {() => T} f @returns {{ value: T, found: Array<{ pos: number, rule: string }> }}
 */
function tolerant(f) {
	reports = [];
	try {
		return { value: f(), found: reports };
	} finally {
		reports = null;
	}
}

// ---- what the parser found ----------------------------------------------------------------------------
const WRAPPERS = ['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion'];

/** The `Target` of the model for the target of an assignment. @param {any} n @returns {any} */
function target(n) {
	if (n.type === 'Identifier') return { identifier: { name: n.name } };
	if (n.type === 'MemberExpression') return 'member';
	if (n.type === 'ParenthesizedExpression') return { paren: { target: target(n.expression) } };
	if (WRAPPERS.includes(n.type)) return target(n.expression);
	if (/^Array(Pattern|Expression)$/.test(n.type)) return { pattern: { elements: n.elements.filter(Boolean).map(element) } };
	if (/^Object(Pattern|Expression)$/.test(n.type)) return { pattern: { elements: n.properties.map((/** @type {any} */ p) => element(p.type === 'Property' ? p.value : p)) } };
	return 'other';
}
/** An element of a pattern, without its default value. @param {any} n */
function element(n) {
	if (n.type === 'RestElement' || n.type === 'SpreadElement') return target(n.argument);
	if (n.type === 'AssignmentPattern') return target(n.left);
	if (n.type === 'AssignmentExpression' && n.operator === '=') return target(n.left);
	return target(n);
}

/** @param {any} n @param {(n: any) => void} f */
function walk(n, f) {
	if (Array.isArray(n)) return n.forEach((c) => walk(c, f));
	if (!n || typeof n !== 'object') return;
	if (typeof n.type === 'string') f(n);
	for (const [k, v] of Object.entries(n)) if (k !== 'loc') walk(v, f);
}

/**
 * The text around one match of an external nonterminal that makes it a program.
 * @type {Record<string, [string, string]>}
 */
const AROUND = {
	expression: ['(', '\n)'],
	eachBlockExpression: ['(', '\n)'],
	pattern: ['(', '\n) => 0'],
	snippetParameters: ['function _', ' {}'],
	lexicalDeclaration: ['', ''],
	program: ['', '']
};

/** The program of one match, with the match at its own offset. @param {string} text @param {boolean} ts @param {{ external: string, start: number, stop: number }} match */
function programOf(text, ts, { external, start, stop }) {
	const [before, after] = AROUND[external];
	const P = /** @type {any} */ (ts ? TSParser : JSParser);
	return P.parse(' '.repeat(start - before.length) + before + text.slice(start, stop) + after, { sourceType: 'module', ecmaVersion: 16, locations: true, preserveParens: true });
}

/** `Findings` for one match (`Found`). @param {string} text @param {boolean} ts @param {{ external: string, start: number, stop: number }} match */
function findings(text, ts, match) {
	const { value, found } = tolerant(() => programOf(text, ts, match));
	/** @type {Map<string, any>} */
	const out = new Map();
	for (const { pos, rule } of found) out.set(`${pos} ${rule}`, { pos, finding: { rule: { rule } } });
	walk(value, (n) => {
		/** @param {string} op @param {any} t */
		const add = (op, t) => out.set(`${t.start} ${op}`, { pos: t.start, finding: { assignment: { op, target: target(t) } } });
		if (n.type === 'AssignmentExpression') add(n.operator === '=' ? 'assign' : 'compound', n.left);
		else if (n.type === 'UpdateExpression') add('update', n.argument);
		else if (/^For(In|Of)Statement$/.test(n.type) && n.left.type !== 'VariableDeclaration') add('forHead', n.left);
	});
	return [...out.values()].sort((a, b) => a.pos - b.pos);
}

/** The source ranges of the nodes of the TypeScript extension in one match. @param {string} text @param {any} match */
function typescriptNodes(text, match) {
	/** @type {Array<[number, number]>} */
	const nodes = [];
	walk(programOf(text, true, match), (n) => {
		if (n.type.startsWith('TS') || n.importKind === 'type' || n.exportKind === 'type') nodes.push([n.start, n.end]);
	});
	return nodes;
}

// ---- the tables ---------------------------------------------------------------------------------------
/**
 * The results of the parser at every position where a signature or a declaration can begin, without its
 * early errors, and what it found there.
 * @param {string} text the preprocessed source text @param {boolean} ts
 */
function parserTable(text, ts) {
	/** @param {number} i */
	const parser = (i) => {
		const p = new /** @type {any} */ (ts ? TSParser : JSParser)({ sourceType: 'module', ecmaVersion: 16, locations: true }, text, i);
		p.nextToken();
		return p;
	};
	/** @type {Array<{ start: number, kind: string, pos: number | null }>} */
	const statements = [];
	/** @type {Array<[number, number]>} */
	const typeParameters = [];
	/** @type {Array<[number, number]>} */
	const parameters = [];
	/** @type {any[]} */
	const found = [];
	const ctx = { source: text, ts, lfOnly: true, error: null };
	for (let i = 0; i < text.length; i++) {
		if (/^(?:let|const|type)\b/.test(text.slice(i))) {
			try {
				const s = tolerant(() => parser(i).parseStatement(null, true, Object.create(null))).value;
				if (s.type === 'VariableDeclaration') {
					statements.push({ start: i, kind: 'declaration', pos: s.end });
					const all = findings(text, ts, { external: 'lexicalDeclaration', start: i, stop: s.end });
					if (all.length) found.push({ ext: 'lexicalDeclaration', start: i, end: s.end, found: all });
				} else statements.push({ start: i, kind: s.type === 'ExpressionStatement' ? 'expressionStatement' : 'other', pos: null });
			} catch (/** @type {any} */ e) {
				if (typeof e.pos !== 'number') throw e;
				statements.push({ start: i, kind: 'fails', pos: e.pos });
			}
		} else if (ts && text[i] === '<') {
			try {
				const p = parser(i);
				typeParameters.push([i, p.tsParseTypeParameters(p.tsParseConstModifier).end]);
			} catch (/** @type {any} */ e) {
				if (typeof e.pos !== 'number') throw e;
			}
		} else if (text[i] === '(') {
			const end = tolerant(() => externals.SnippetParameters.match(ctx, i)).value;
			if (end < 0) continue;
			parameters.push([i + 1, end]);
			if (i < AROUND.snippetParameters[0].length) continue; // before the first possible `(` of a snippet block
			const all = findings(text, ts, { external: 'snippetParameters', start: i, stop: end });
			if (all.length) found.push({ ext: 'snippetParameters', start: i + 1, end, found: all });
		}
	}
	return { parser: { statements, typeParameters, parameters, annotations: [] }, found };
}

const NAMES = /** @type {Record<string, string>} */ ({ expression: 'Expression', eachBlockExpression: 'EachBlockExpression', pattern: 'Pattern', program: 'Program' });

/** A `SideTable` of the model. @param {string} text @param {boolean} ts @param {any[]} answers the answers with the early errors */
function side(text, ts, answers) {
	const { parser, found } = parserTable(text, ts);
	const table = [];
	for (const e of answers) {
		if (e.external === 'snippetParameters' || e.external === 'lexicalDeclaration') continue; // the model computes them
		if (!NAMES[e.external]) {
			table.push(e);
			continue;
		}
		const ctx = { source: text, ts, lfOnly: true, error: null };
		const end = e.stop ?? tolerant(() => externals[NAMES[e.external]].match(ctx, e.start)).value;
		const raw = { ...e, stop: end >= 0 ? end : null };
		table.push(raw);
		if (raw.stop === null) continue;
		let all = findings(text, ts, raw);
		// `findings` reads a pattern as the parameters of an arrow function; two equal names are no error of @Pattern
		if (e.external === 'pattern' && e.stop !== null) all = all.filter((f) => f.finding.rule?.rule !== 'duplicateParameter');
		if (e.stop !== null && all.some((f) => f.finding.rule)) throw new Error(`the parser accepts ${text.slice(e.start, e.stop)}, and reports an early error without them`);
		if (all.length) found.push({ ext: e.external, start: e.start, end: raw.stop, found: all });
	}
	return { externals: table, parser, found };
}

const NONE = { externals: [], parser: { statements: [], typeParameters: [], parameters: [], annotations: [] }, found: [] };

/** The input of `typescript-source` for a source text. @param {string} source */
function sourceItem(source) {
	if (/[^\0-\x7f]/.test(source)) throw new Error('the source texts of this script are ASCII');
	const { text, ts } = preprocess(source);
	const item = astItem(source);
	if (ts) return { source, js: NONE, ts: side(text, true, item.externals), typed: [] };
	const typed = (item.externalsTs ?? [])
		.filter((/** @type {any} */ e) => e.stop !== null && AROUND[e.external])
		.map((/** @type {any} */ e) => ({ ext: e.external, start: e.start, end: e.stop, nodes: typescriptNodes(text, e) }));
	return { source, js: side(text, false, item.externals), ts: item.externalsTs ? side(text, true, item.externalsTs) : NONE, typed };
}

// ---- the cases ----------------------------------------------------------------------------------------
const START = 'scope.expr.tag-start';
const STRICT = 'scope.expr.strict';
const TARGET = 'scope.assign.invalid-target';
const LANG = 'ts.lang';
const ANY = 'ts.lang-any-script';
const NO = 'ts.no-lang';
const GENERICS = 'ts.generics';
const JS = 'js_parse_error';

/**
 * [name, requirements, description, source, code (null when the source text is accepted), the text of the rendered component].
 * @type {Array<[string, string[], string, string, string | null, string?]>}
 */
const CASES = [
	['tag-start-regexp', [START], 'An expression tag that begins with a regular expression literal, at the root', "{/a/.test('a')}", 'block_unexpected_close'],
	['tag-start-element', [START], 'White space before the regular expression literal, in an element', "<p>{ /a/.test('a')}</p>", 'block_unexpected_close'],
	['tag-start-hash', [START], 'An expression tag that would begin with a private name is read as a block', '<p>{#a in b}</p>', 'expected_block_type'],
	['tag-start-colon', [START], 'A colon at the start of a tag at the root is read as a clause of a block', '{:a}', 'block_invalid_continuation_placement'],
	['tag-start-at', [START], 'An @ at the start of a tag is read as a special tag', '<p>{ @a}</p>', 'expected_tag'],
	['tag-start-accepted', [START], 'A regular expression literal in parentheses, and expressions after comments', "<p>{(/a/).test('a')} {/* # */ 1} {// @\n2} { ('#') }</p>", null, 'true 1 2 #'],

	['strict-with', [STRICT], 'A with statement in a template expression', '<p title={() => { with (Math) max(1); }}></p>', JS],
	['strict-delete', [STRICT], 'delete of an identifier in the test of an if block', '{#if delete x}{/if}', JS],
	['strict-octal', [STRICT], 'A legacy octal literal in an expression tag', '<p>{010}</p>', JS],
	['strict-octal-escape', [STRICT], 'A legacy octal escape in the value of a key block', "{#key '\\01'}{/key}", JS],
	['strict-parameters', [STRICT], 'Two parameters with the same name in the key of an each block', '{#each [1] as n (function (a, a) {})}{/each}', JS],
	['strict-eval', [STRICT], 'A snippet parameter with the name eval', '{#snippet f(eval)}{/snippet}', JS],
	['strict-arguments', [STRICT], 'arguments as a name in the context pattern of an each block', '{#each [[1]] as [arguments]}{/each}', JS],
	['strict-reserved', [STRICT], 'A name that is reserved in strict mode code, in an html tag', '{@html [interface]}', JS],
	['strict-await', [STRICT], 'await as an identifier, which only module code forbids', '{#await function await() {}}{/await}', JS],
	['strict-const', [STRICT], 'delete of an identifier in a const tag', '{#if true}{@const y = delete x}{/if}', JS],
	['strict-declaration', [STRICT], 'A legacy octal literal in a declaration tag', '{let y = 010}', JS],
	['strict-script', [STRICT], 'delete of a variable in a function of the instance script', '<script>\n\tlet x = 1;\n\tconst f = () => delete x;\n</script>', JS],
	['strict-redeclared', [STRICT], 'Two declarations of the same name in a function, an early error of all code, in a spread attribute', '<p {...(() => { let a; let a; })()}></p>', JS],
	['strict-attach', [STRICT], 'delete of an identifier in an attach tag', '<p {@attach () => { delete x; }}></p>', JS],
	['strict-export', [STRICT], 'Two exports with the same name, an early error of module code, in the module script', '<script module>\n\tconst a = 1;\n\texport { a, a };\n</script>', JS],
	['strict-typescript', [STRICT, LANG], 'delete of an identifier in a template expression with TypeScript', '<script lang="ts">\n\tlet x: number = 1;\n</script>\n\n{#if delete x}{/if}', JS],
	['strict-accepted', [STRICT], 'Near misses: delete of a property, 0o10, \\0, parameters with different names, and names that contain the forbidden ones', "<script>\n\tconst o = { a: 1 };\n</script>\n\n{#if delete o.a}{0o10}{/if}{#key '\\0'}{/key}{#snippet f(evals, args)}{evals}{args}{/snippet}{@html [o.interface, (function (a, b) {}).name]}", null],

	['target-call', [TARGET], 'A call as the target of =, in an expression tag', '{f() = 1}', JS],
	['target-literal', [TARGET], 'A number as the operand of ++', '{1++}', JS],
	['target-prefix', [TARGET], 'An operator expression as the operand of --, in an attribute', '<p title={--(a + b)}></p>', JS],
	['target-chain', [TARGET], 'An optional chain as the target of =, in the test of an if block', '{#if (a?.b = 1)}{/if}', JS],
	['target-compound', [TARGET], 'An array pattern as the target of +=, in an event handler', '<button onclick={() => ([a] += 1)}>x</button>', JS],
	['target-logical', [TARGET], 'A call as the target of ??=, in a render tag', '{@render (f() ??= g)()}', JS],
	['target-pattern', [TARGET], 'A call as a target in an object pattern, in a const tag', '{#if true}{@const y = ({ a: b() } = c)}{/if}', JS],
	['target-parenthesized', [TARGET], 'An array pattern in parentheses, in the default value of a snippet parameter', '{#snippet f(a = (([b]) = c))}{/snippet}', JS],
	['target-eval', [TARGET, STRICT], 'eval as the target of =, in the expression of an each block', '{#each (eval = []) as x}{x}{/each}', JS],
	['target-script', [TARGET], 'A call as the head of a for-of statement, in the module script', '<script module>\n\tfunction f() {}\n\tfor (f() of []);\n</script>', JS],
	['target-typescript', [TARGET, LANG], 'A call with a type assertion as the operand of ++', '<script lang="ts">\n\tfunction f(): any {}\n\t(f() as any)++;\n</script>', JS],
	['target-accepted', [TARGET], 'Near misses: members, identifiers in parentheses, and patterns with nested targets and default values', '<script>\n\tlet a = 1, b, o = { p: [] };\n\tfunction f() {\n\t\t(a) = 1;\n\t\tf().x = 1;\n\t\t[a, , (o.a) = 2, ...o.p] = [];\n\t\t({ x: { y: [b] }, a = 1 } = o);\n\t\t(o.a)++;\n\t\to[0] ??= 1;\n\t\tfor ([a, o.a] of []);\n\t\tfor (o.a in o);\n\t}\n</script>\n\n<button onclick={() => (((a)) += 1)}>{a}{b}</button><button onclick={f}>x</button>', null],

	['lang-everywhere', [LANG], 'Type annotations and assertions in both scripts and in every kind of template expression', '<script module lang="ts">\n\texport type A = { v: number };\n</script>\n\n<script lang="ts">\n\tlet items: A[] = [{ v: 1 }];\n</script>\n\n{#each items as { v }: A, i (i as number)}<p title={v as any}>{(v as number)!}</p>{/each}\n{#await items then [x]: A[]}{x.v}{/await}\n{#snippet s<T>(x: T, y?: A)}{@const z: T = x}{z}{y}{/snippet}\n{@render s<number>(1 satisfies number)}', null],
	['lang-module-only', [ANY], 'lang="ts" on the module script, with types in the instance script and the template', '<script module lang="ts">\n\ttype A = number;\n</script>\n\n<script>\n\tlet a: A = 1;\n</script>\n\n{a as A}', null],
	['lang-instance-only', [ANY], 'lang=ts without quotes on the instance script, after a module script with types and the template', "{1 as number}\n<script module>\n\texport const a: number = 1;\n</script>\n\n<script lang=ts>\n\tlet b: number = a;\n</script>\n\n{b}", null],
	['lang-js-first', [ANY, NO], 'lang="js" on the module script before lang="ts" on the instance script', '<script module lang="js"></script>\n\n<script lang="ts">\n\tlet a: number = 1;\n</script>', JS],
	['lang-ts-first', [ANY], 'lang="ts" on the module script before lang="js" on the instance script', '<script module lang=\'ts\'></script>\n\n<script lang="js">\n\tlet a: number = 1;\n</script>\n\n{a as any}', null],
	['lang-comment', [ANY, NO], 'lang="ts" on a script in a comment only', '<!-- <script lang="ts"></script> -->\n<script>\n\tlet a: number = 1;\n</script>', JS],
	['lang-after-comment', [ANY], 'A script with lang="js" in a comment before lang="ts"', '<!-- <script lang="js"></script> -->\n<script lang="ts">\n\tlet a: number = 1;\n</script>\n\n{a!}', null],

	['no-lang-annotation', [NO], 'A type annotation in a script without lang', '<script>\n\tlet a: number = 1;\n</script>', JS],
	['no-lang-typescript', [NO], 'lang="typescript"', '<script lang="typescript">\n\tlet a: number = 1;\n</script>', JS],
	['no-lang-as', [NO], 'A type assertion in an expression tag', '<p>{1 as number}</p>', JS],
	['no-lang-non-null', [NO], 'A non-null assertion in an attribute', '<p title={document!}></p>', JS],
	['no-lang-each', [NO], 'A type annotation of the context of an each block', '{#each [1] as n: number}{n}{/each}', JS],
	['no-lang-snippet', [NO], 'A type annotation of a snippet parameter', '{#snippet f(a: number)}{a}{/snippet}', JS],
	['no-lang-snippet-types', [NO], 'Type parameters and a type annotation of a snippet block', '{#snippet f<T>(a: T)}{a}{/snippet}', JS],
	['no-lang-const', [NO], 'A type annotation in a const tag', '{#if true}{@const a: number = 1}{a}{/if}', JS],
	['no-lang-accepted', [NO], 'lang="typescript" and lang="js" on scripts without types', '<script module lang="typescript">\n\texport const a = 1;\n</script>\n\n<script lang="js">\n\tlet as = 1;\n</script>\n\n{(as)}{a}', null],

	['generics', [GENERICS], 'A value that is no type parameter list, without TypeScript', '<script generics="< {T} const (">\n\tlet a = 1;\n</script>\n\n{a}', null],
	['generics-ts', [GENERICS, ANY], 'A value with > before lang="ts", which stays the lang attribute of the component', '<script generics="T extends A<B>" lang="ts">\n\tlet a: number = 1;\n</script>\n\n{a}', null],
	['generics-no-value', [GENERICS], 'No value, with TypeScript', '<script lang="ts" generics>\n\tlet a: number = 1;\n</script>\n\n{a}', null]
];

/** Svelte modules with TypeScript syntax (ts.module-file). @type {Array<[string, string, string]>} */
const MODULES = [
	['module-annotation', 'A type annotation of a parameter in a Svelte module', 'export const f = (a: number) => a;'],
	['module-lang', 'A script start tag in a comment does not enable TypeScript in a Svelte module', '// <script lang="ts">\ninterface A {}\nexport const a = 1;'],
	['module-as', 'A type assertion of a state in a Svelte module', 'export const a = $state({} as any);']
];

/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

const header = `// Generated by tools/lean-packages/03-scoping-08.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg03Scoping08*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @type {string[]} */
const problems = [];
/** @param {string} name @param {string[]} spec @param {string} description @param {string[]} rest */
const add = (name, spec, description, rest) =>
	files.set(`${name}/test.js`, `${header}\nexport default defineTest({\n${[`spec: ${JSON.stringify(spec)}`, `description: ${JSON.stringify(`${description} (generated from the Lean model)`)}`, ...rest].map((l) => `\t${l}`).join(',\n')}\n});\n`);

const outs = CASES.map(([name, , , source]) => {
	try {
		return model('typescript-source', { items: [sourceItem(source)] })[0];
	} catch (e) {
		problems.push(`${name}: ${/** @type {any} */ (e).stderr || /** @type {any} */ (e).stack}`);
		return null;
	}
});
CASES.forEach(([name, spec, description, source, code, html], i) => {
	const o = outs[i];
	if (!o) return;
	if (o.ts !== preprocess(source).ts) problems.push(`${name}: [TS] is ${o.ts} in the model`);
	if ((o.code ?? null) !== code) {
		problems.push(`${name}: the model ${o.ok ? 'accepts' : `rejects (${o.code})`} the source text, the case expects ${code ?? 'acceptance'}`);
		return;
	}
	files.set(`${name}/main.svelte`, source);
	if (code !== null) add(name, spec, description, [`kind: 'compile-error'`, `error: { code: ${JSON.stringify(code)} }`]);
	else if (html !== undefined) add(name, spec, description, [`kind: 'runtime'`, `html: ${JSON.stringify(`<p>${html}</p>`)}`]);
	else add(name, spec, description, [`kind: 'compile'`, ...(spec.includes(GENERICS) ? ['warnings: []'] : [])]);
});

for (const [name, description, code] of MODULES) {
	/** @type {any} */
	let error = null;
	try {
		/** @type {any} */ (JSParser).parse(code, { sourceType: 'module', ecmaVersion: 16 });
	} catch (e) {
		error = e;
	}
	/** @type {any} */ (TSParser).parse(code, { sourceType: 'module', ecmaVersion: 16, locations: true });
	if (!error) throw new Error(`${name}: the source text is ECMAScript`);
	const [out] = model('module-source', [{ source: [...code].map((c) => c.codePointAt(0)), js: null, ts: null, compileOptions: optValue({}, '') }]);
	if (out.result?.syntaxError !== JS) problems.push(`${name}: the model gives ${JSON.stringify(out)}`);
	files.set(`${name}/main.svelte.js`, code);
	add(name, ['ts.module-file'], description, [`kind: 'compile-error'`, `error: { code: '${JS}' }`]);
}
if (problems.length) {
	console.error(problems.join('\n'));
	process.exit(1);
}

// ---- the files ----------------------------------------------------------------------------------------
/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, text] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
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
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${CASES.length + MODULES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
