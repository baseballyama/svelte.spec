#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-syntax-full) from the complete classifier of
 * syntax errors and the construction of style sheets of the Lean model of the syntax
 * (formal/lean/SvelteSyntax, SyntaxFull*.lean, Annex D.4, the `ast-full` command):
 *
 * - `error` cases: the expected code of a syntax error is the code that `syntaxErrorFull` gives
 *   (html.autoclose.end-tag-error-autoclosed, decl.invalid-type, the codes of
 *   `@LexicalDeclaration`, `@Pattern` and `@SnippetParameters`, if.continuation-precedence);
 * - `accepted` cases: source texts that the grammar matches and the model constructs
 *   (notation.external.pattern.comments, notation.external.snippet-parameters.no-strings,
 *   css.syntax.nth);
 * - `style` cases: the model constructs the style sheet of `<style>css</style>`
 *   (sec-style-sheet-abstract-syntax); the generator writes, for each complex selector of the
 *   first rule, an element that the selector names (its type, the values of its class and id
 *   selectors, its attribute selectors with `=`), and the test checks that the element has the
 *   color that the value of the `color` declaration of the model names.
 *
 *   node tools/lean-syntax/gen-full-tests.js [--check]
 *
 * With --check, nothing is written; the script fails if a generated file would change. The
 * answers of the external nonterminals come from the JavaScript oracle (front.js); the answers of
 * the declaration oracle (`DeclOracle`, sec-externallexicaldeclaration) are computed here with the
 * ECMAScript parser of grammar/reference.js.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from './front.js';
import { preprocess } from '../../grammar/externals.js';
import { JSParser, TSParser } from '../../grammar/reference.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-syntax-full');
const check = process.argv.includes('--check');

/** How to run `ast-full`: the executable when it provides the command, and otherwise the runner
 *  tools/lean-syntax/run-full.lean through `lake env lean --run` (same input and output). */
function astFullCommand() {
	if (process.env.SVELTE_MODEL_BIN) return { cmd: BIN, args: ['ast-full'], cwd: ROOT };
	const srcDir = path.join(ROOT, 'formal/lean/SvelteSyntax');
	const newest = Math.max(...fs.readdirSync(srcDir).map((f) => fs.statSync(path.join(srcDir, f)).mtimeMs));
	if (fs.existsSync(BIN) && fs.statSync(BIN).mtimeMs > newest) {
		try {
			const cmds = JSON.parse(execFileSync(BIN, ['commands'], { encoding: 'utf8' }));
			if (cmds.some((c) => c.name === 'ast-full' && c.implemented)) return { cmd: BIN, args: ['ast-full'], cwd: ROOT };
		} catch {}
	}
	const elan = path.join(ROOT, '.tools/elan');
	const env = { ...process.env };
	let lake = 'lake';
	if (fs.existsSync(path.join(elan, 'bin/lake'))) {
		lake = path.join(elan, 'bin/lake');
		env.ELAN_HOME = elan;
		env.PATH = `${path.join(elan, 'bin')}:${env.PATH}`;
	}
	return { cmd: lake, args: ['env', 'lean', '--run', path.join(ROOT, 'tools/lean-syntax/run-full.lean')], cwd: path.join(ROOT, 'formal/lean'), env };
}

/**
 * The answers of the declaration oracle (sec-externallexicaldeclaration steps 3 and 4) at the
 * positions where `@LexicalDeclaration` failed: where the ECMAScript parser fails, or whether
 * the statement that it parses is an expression statement or another statement that is not a
 * `let` or `const` declaration. Positions are code point offsets of [[Source]].
 * @param {string} source
 * @param {any} item
 */
function declarations(source, item) {
	const pre = preprocess(source);
	const text = pre.text;
	/** @type {number[]} */
	const cpToU16 = [];
	for (let u = 0; u < text.length; u += /** @type {number} */ (text.codePointAt(u)) > 0xffff ? 2 : 1) cpToU16.push(u);
	cpToU16.push(text.length);
	const u16ToCp = new Map(cpToU16.map((u, c) => [u, c]));
	const out = [];
	for (const e of item.externals) {
		if (e.external !== 'lexicalDeclaration' || e.stop !== null) continue;
		const start = cpToU16[e.start];
		const Parser = /** @type {any} */ (pre.ts ? TSParser : JSParser);
		/** @type {any} */
		let statement;
		try {
			const p = new Parser({ sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} }, text, start);
			p.nextToken();
			statement = p.parseStatement(null, true, Object.create(null));
		} catch (/** @type {any} */ err) {
			const pos = typeof err?.pos === 'number' ? err.pos : start;
			out.push({ start: e.start, kind: 'parser', pos: u16ToCp.get(Math.min(pos, text.length)) ?? e.start });
			continue;
		}
		if (statement.type === 'ExpressionStatement') out.push({ start: e.start, kind: 'expressionStatement' });
		else if (!(statement.type === 'VariableDeclaration' && (statement.kind === 'let' || statement.kind === 'const')))
			out.push({ start: e.start, kind: 'otherStatement' });
	}
	return out;
}

/** @param {string} source */
const item = (source) => {
	const it = astItem(source);
	return { ...it, declarations: declarations(source, it) };
};

const TS = '<script lang="ts"></script>\n\n';

/**
 * @type {{ name: string, spec: string[], description: string, source: string }[]}
 */
const ERRORS = [
	// html.autoclose.end-tag-error-autoclosed (sec-closed-by-end-tag, HandleEndTag step 3.b)
	{ name: 'autoclosed-root', spec: ['html.autoclose.end-tag-error-autoclosed'], description: 'the end tag of a p closed by a div start tag at the component root', source: '<p><div></div></p>' },
	{ name: 'autoclosed-after-sibling', spec: ['html.autoclose.end-tag-error-autoclosed'], description: 'lastAutoClosed is kept when a sibling element is closed by its end tag, since the stack is not shorter than its depth', source: '<p><div></div><span></span></p>' },
	{ name: 'autoclosed-after-block', spec: ['html.autoclose.end-tag-error-autoclosed'], description: 'HandleEndTag step 5 is the only step that sets lastAutoClosed to empty, so closing the if block that contained the p does not', source: '{#if true}<p><div></div>{/if}</p>' },
	{ name: 'autoclosed-in-each', spec: ['html.autoclose.end-tag-error-autoclosed'], description: 'the end tag of a p closed by a div start tag inside an each block, after the each block', source: '{#each [1] as y}<p><div></div>{/each}</p>' },
	{ name: 'autoclosed-reset-by-parent', spec: ['html.autoclose.end-tag-error', 'html.autoclose.end-tag-error-autoclosed'], description: 'the end tag of the parent of the p sets lastAutoClosed to empty (HandleEndTag step 5)', source: '<div><p><div></div></div></p>' },
	{ name: 'autoclosed-reset-li', spec: ['html.autoclose.end-tag-error', 'html.autoclose.end-tag-error-autoclosed'], description: 'a li closed by a li start tag, then the end tag of the list', source: '<ul><li>a<li>b</ul></li>' },
	{ name: 'autoclosed-other-name', spec: ['html.autoclose.end-tag-error'], description: 'an end tag that does not name the element of lastAutoClosed', source: '<p><div></div></span>' },
	// decl.invalid-type (second case) and sec-externallexicaldeclaration step 3
	{ name: 'declaration-labeled', spec: ['decl.invalid-type'], description: 'type followed by a colon is a labeled statement', source: '{type: 1}' },
	{ name: 'declaration-type-alias-ts', spec: ['decl.invalid-type'], description: 'a TypeScript type alias declaration', source: TS + '{type T = string}' },
	{ name: 'declaration-const-enum-ts', spec: ['decl.invalid-type'], description: 'a TypeScript const enum declaration', source: TS + '{const enum E { A }}' },
	{ name: 'declaration-type-alias-js', spec: ['notation.external.lexical-declaration.error'], description: 'without lang="ts", a type alias does not parse: the parser fails before the end of the source text', source: '{type T = string}' },
	{ name: 'declaration-eof', spec: ['notation.external.lexical-declaration.eof'], description: 'the parser fails at the end of the source text', source: '{let x = ' },
	{ name: 'declaration-parse-error', spec: ['notation.external.lexical-declaration.error'], description: 'the parser fails before the end of the source text', source: '{let x = )}' },
	{ name: 'declaration-word-boundary', spec: ['decl.invalid-type'], description: 'typeA is not the word type (step 2 of ExternalLexicalDeclaration requires a word boundary), so the labeled statement typeA: 1 is not a declaration tag', source: '{typeA: 1}' },
	{ name: 'declaration-parse-error-in-element', spec: ['notation.external.lexical-declaration.error'], description: 'the declaration reaches the end tag of the element, where the parser fails', source: '<div>{let x = </div>' },
	// @Pattern (sec-externalpattern) and @SnippetParameters (sec-externalsnippetparameters)
	{ name: 'pattern-template-unterminated', spec: ['notation.external.bracket-matching.unterminated-string'], description: 'a template literal in a pattern that is not closed', source: '{#each [] as {a = `x}{/each}' },
	{ name: 'pattern-eof', spec: ['notation.external.pattern.error-unterminated'], description: 'an array pattern that is not closed before the end of the source text', source: '{#each xs as [a' },
	{ name: 'pattern-object-mismatch', spec: ['notation.external.pattern.error-bracket'], description: 'an object pattern closed by )', source: '{#each [] as {a)}{/each}' },
	{ name: 'pattern-reserved', spec: ['notation.identifier.error-reserved'], description: 'a template reserved word as the context of an each block', source: '{#each [] as default}{/each}' },
	{ name: 'pattern-member-target', spec: ['notation.external.pattern.binding'], description: 'a member expression as the target of an object pattern: its brackets match, and it is not a binding pattern', source: '{#each [{ a: 1 }] as { a: o.x }}{/each}' },
	{ name: 'snippet-parameters-member-target', spec: ['notation.external.snippet-parameters.arrow'], description: 'a member expression as the target of a pattern in a parameter list', source: '{#snippet f({ a: o.x })}{/snippet}' },
	{ name: 'snippet-no-parameters', spec: ['snippet.syntax.parameters-required'], description: 'a snippet name not followed by a parameter list', source: '{#snippet f}{/snippet}' },
	// sec-style-sheet-syntax-errors: inside a top-level style element, a literal is a token that
	// fails where it begins (`inStyle`)
	{ name: 'css-markup-before-end-tag', spec: ['css.syntax.expected-identifier'], description: 'markup between the rules and the end tag of a style element: </style does not continue at <b', source: '<p>a</p>\n<style>\n\tp {}\n\t<b>x</b>\n</style>' },
	{ name: 'css-partial-cdo', spec: ['css.syntax.expected-identifier', 'css.syntax.cdo-cdc'], description: '<!- is not <!--, so a selector is read at <', source: '<p>a</p>\n<style>\n\t<!- p {}\n</style>' },
	{ name: 'css-partial-cdc', spec: ['css.syntax.expected-identifier', 'css.syntax.cdo-cdc'], description: '- after a rule is not -->, so a selector is read at -', source: '<p>a</p>\n<style>\n\tp {} -\n</style>' },
	// if.continuation-precedence
	{ name: 'if-elseif-after-else', spec: ['if.elseif-spelling', 'if.continuation-precedence'], description: 'else immediately followed by if after the else clause', source: '{#if true}x{:else}y{:elseif false}z{/if}' },
	{ name: 'if-else-eof', spec: ['if.continuation-invalid', 'if.else-duplicate'], description: '{:else at the end of the source text in an if block without an else clause', source: '{#if true}x{:else' },
	{ name: 'if-else-space-eof', spec: ['if.continuation-invalid', 'if.else-duplicate'], description: '{:else and white space at the end of the source text in an if block without an else clause', source: '{#if true}x{:else ' },
	{ name: 'each-else-eof', spec: ['each.continuation-invalid', 'each.else-duplicate'], description: '{:else at the end of the source text in an each block without an else clause', source: '{#each [1] as y}x{:else' },
	{ name: 'if-elsewhere-after-else', spec: ['if.continuation-precedence', 'if.else-duplicate'], description: 'else followed by letters after the else clause', source: '{#if true}x{:else}y{:elsewhere}z{/if}' }
];

/**
 * Source texts that the grammar matches: the test checks that they compile without a warning.
 * @type {{ name: string, spec: string[], description: string, source: string }[]}
 */
const ACCEPTED = [
	{ name: 'pattern-comment-block', spec: ['notation.external.pattern.comments'], description: 'brackets in a block comment of an object pattern do not end it', source: '{#each [{ a: 1 }] as { a /* } ] ) */ }}{a}{/each}' },
	{ name: 'pattern-comment-line', spec: ['notation.external.pattern.comments'], description: 'a bracket in a line comment of an array pattern does not end it', source: '{#each [[1, 2]] as [a, // ]\n b]}{a}{b}{/each}' },
	{ name: 'pattern-comment-quote', spec: ['notation.external.pattern.comments'], description: 'a quote in a comment of an array pattern does not begin a string literal', source: '{#each [[1]] as [a /* it\'s */]}{a}{/each}' },
	{ name: 'snippet-parameters-literals', spec: ['notation.external.snippet-parameters.no-strings'], description: 'parentheses in string, template and regular expression literals of a parameter list are not counted', source: '{#snippet f(a = ")", b = `(`, c = /[)]/)}{a}{b}{c}{/snippet}' },
	{ name: 'snippet-parameters-comments', spec: ['notation.external.snippet-parameters.no-strings'], description: 'parentheses in comments of a parameter list are not counted', source: '{#snippet f(a /* ( */, b // (\n)}{a}{b}{/snippet}' },
	{ name: 'css-nth-signed', spec: ['css.syntax.nth'], description: 'An+B expressions with a negative coefficient or integer', source: nth(['-1', '-2n', '-2n-1', '-2n - 1', '-2n+3']) },
	{ name: 'css-nth-upper-case', spec: ['css.syntax.nth'], description: 'An+B expressions with an upper-case N', source: nth(['2N', '2N+1', '+3N - 1', '-N+3']) },
	{ name: 'css-nth-signed-of', spec: ['css.syntax.nth'], description: 'An+B expressions with a sign or an upper-case N and an of clause', source: nth(['-1 of .x', '-2n-1 of .x', '2N of .x']) }
];

/**
 * A component whose style sheet has one rule for each An+B expression.
 * @param {string[]} exprs
 */
function nth(exprs) {
	return `<ul><li class="x">a</li></ul>\n\n<style>\n${exprs.map((e) => `\tli:nth-child(${e}) { color: red; }\n`).join('')}</style>\n`;
}

/**
 * @type {{ name: string, spec: string[], description: string, css: string }[]}
 */
const STYLES = [
	{ name: 'css-value-comments', spec: ['css.syntax.accept'], description: 'comments around the value of a declaration are not part of it', css: 'p { color: /* c */ red /* d */; }' },
	{ name: 'css-ident-hex-escape', spec: ['css.analysis.escapes', 'css.syntax.accept'], description: 'a class name with a hexadecimal escape followed by a space: the value of .\\41 b is Ab', css: '.\\41 b { color: blue; }' },
	{ name: 'css-ident-simple-escape', spec: ['css.analysis.escapes', 'css.syntax.accept'], description: 'a class name with an escape that is not hexadecimal: the value of .a\\.b is a.b', css: '.a\\.b { color: green; }' },
	{ name: 'css-selector-list', spec: ['css.syntax.accept'], description: 'a selector list of two complex selectors', css: 'p, span.x { color: red; }' },
	{ name: 'css-attribute-quoted', spec: ['css.syntax.accept'], description: 'the value of an attribute selector is the text between the quotes', css: 'p[title="a b"] { color: blue; }' },
	{ name: 'css-url-semicolon', spec: ['css.syntax.strings-and-urls'], description: 'a ; inside url(...) does not end the value, so the next declaration is the color', css: 'p { background: url(a;b); color: red; }' },
	{ name: 'css-url-upper-case', spec: ['css.syntax.strings-and-urls'], description: 'the name of URL(...) is matched ASCII case-insensitively: ; { and } inside it do not end the value', css: 'p { background: URL(a;{b}); color: red; }' },
	{ name: 'css-url-escaped-upper-case', spec: ['css.syntax.strings-and-urls'], description: 'Url( with an escape before the first letter also opens a URL', css: 'p { background: \\Url({;b}); color: blue; }' },
	{ name: 'css-string-brace', spec: ['css.syntax.strings-and-urls'], description: 'a } inside a string does not end the block', css: 'p { content: "}"; color: blue; }' },
	{ name: 'css-custom-empty', spec: ['css.syntax.custom-property-empty'], description: 'a custom property with an empty value, followed by the color', css: 'p { --x: ; color: green; }' },
	{ name: 'css-cdo-cdc', spec: ['css.syntax.cdo-cdc'], description: '<!-- and --> between top-level rules are separators', css: '<!-- p { color: red; } -->' }
];

const COLORS = { red: 'rgb(255, 0, 0)', blue: 'rgb(0, 0, 255)', green: 'rgb(0, 128, 0)' };

/** Escape for a double-quoted attribute value. */
const escAttr = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/\{/g, '&#123;');

/**
 * The element that a complex selector of the model names (its last compound selector).
 * @param {any} complex
 */
function elementFor(complex) {
	const rel = complex.relatives[complex.relatives.length - 1];
	let name = 'p';
	const classes = [];
	const attrs = [];
	for (const s of rel.selectors) {
		if (s.type && s.type.name !== '*') name = s.type.name;
		else if (s.class_) classes.push(s.class_.name);
		else if (s.id) attrs.push(['id', s.id.name]);
		else if (s.attribute) {
			if (s.attribute.matcher && s.attribute.matcher !== 'equals') throw new Error('matcher not supported');
			attrs.push([s.attribute.name, s.attribute.value ?? '']);
		} else throw new Error('selector not supported: ' + JSON.stringify(s));
	}
	if (classes.length) attrs.unshift(['class', classes.join(' ')]);
	return `<${name}${attrs.map(([k, v]) => ` ${k}="${escAttr(v)}"`).join('')}>x</${name}>`;
}

const header = `// Generated by tools/lean-syntax/gen-full-tests.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, SyntaxFull*.lean, Annex D.4, \`ast-full\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const command = astFullCommand();
const errorOuts = await runAst(ERRORS.map((c) => item(c.source)), { command });
const acceptedOuts = await runAst(ACCEPTED.map((c) => item(c.source)), { command });
const styleOuts = await runAst(STYLES.map((c) => item(`<style>\n\t${c.css}\n</style>`)), { command });

/** @type {Array<{ name: string, files: Record<string, string> }>} */
const tests = [];
for (const [i, c] of ERRORS.entries()) {
	const o = errorOuts[i];
	if (o.ok) throw new Error(`${c.name}: the model accepts the source text`);
	tests.push({
		name: c.name,
		files: {
			'main.svelte': c.source,
			'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ' (generated from the Lean model)')},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(o.error.code)} }
});
`
		}
	});
}
for (const [i, c] of ACCEPTED.entries()) {
	const o = acceptedOuts[i];
	if (!o.ok) throw new Error(`${c.name}: the model rejects the source text with ${o.error.code}`);
	tests.push({
		name: c.name,
		files: {
			'main.svelte': c.source,
			'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ' (generated from the Lean model)')},
	kind: 'compile',
	warnings: []
});
`
		}
	});
}
for (const [i, c] of STYLES.entries()) {
	const o = styleOuts[i];
	if (!o.ok) throw new Error(`${c.name}: the model rejects the style sheet with ${o.error.code}`);
	const sheet = o.component.styles[0].sheet;
	const rule = sheet.children.find((n) => n.rule)?.rule.r;
	if (!rule) throw new Error(`${c.name}: no rule`);
	const decl = rule.block.map((n) => n.declaration?.d).find((d) => d?.property === 'color');
	if (!decl || !(decl.value in COLORS)) throw new Error(`${c.name}: no color declaration with a known value`);
	const elements = rule.prelude.selectors.map(elementFor);
	const color = COLORS[/** @type {keyof typeof COLORS} */ (decl.value)];
	tests.push({
		name: c.name,
		files: {
			'main.svelte': `${elements.join('\n')}\n\n<style>\n\t${c.css}\n</style>\n`,
			'test.js': `${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ` (generated from the Lean model: the rule has ${elements.length} complex selector(s) and the value of color is ${decl.value})`)},
	kind: 'runtime',
	test({ target, assert, window }) {
		const els = target.querySelectorAll('*');
		assert.equal(els.length, ${elements.length});
		for (const el of els) assert.equal(window.getComputedStyle(el).color, ${JSON.stringify(color)});
	}
});
`
		}
	});
}

let changed = 0;
const names = new Set();
for (const t of tests) {
	if (names.has(t.name)) throw new Error(`duplicate name ${t.name}`);
	names.add(t.name);
	const dir = path.join(OUT, t.name);
	for (const [f, text] of Object.entries(t.files)) {
		const p = path.join(dir, f);
		const old = fs.existsSync(p) ? fs.readFileSync(p, 'utf8') : null;
		if (old === text) continue;
		changed++;
		if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
		else {
			fs.mkdirSync(dir, { recursive: true });
			fs.writeFileSync(p, text);
		}
	}
}
if (fs.existsSync(OUT)) {
	for (const d of fs.readdirSync(OUT)) {
		if (!names.has(d)) {
			changed++;
			if (check) console.error(`extra: ${path.relative(ROOT, path.join(OUT, d))}`);
			else fs.rmSync(path.join(OUT, d), { recursive: true, force: true });
		}
	}
}
console.log(`${tests.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
