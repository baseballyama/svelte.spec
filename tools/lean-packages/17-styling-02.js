#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-02) for the codes of the syntax
 * errors of style sheets (sec-style-sheet-syntax-errors) from the Lean model (`svelte-model css-code`,
 * formal/lean/SvelteSyntax/Pkg17Styling02Command.lean), which runs `cssStop`, the definition that the
 * theorems of formal/lean/SvelteSyntax/Pkg17Styling02Codes.lean are about.
 *
 * Each case is one content of a top-level `style` element, for one kind of position at which the
 * theorems let a content stop; the test checks the code. The model gives the code; the family says
 * which one the case is meant for, and the script fails if the two differ.
 *
 * Families: `identifier-*` (css.syntax.expected-identifier), `combinator-*`
 * (css.syntax.trailing-combinator), `empty-*` (css.syntax.empty-declaration), `token-eof-*`
 * (css.syntax.expected-token-eof), `eof-*` (css.syntax.unexpected-eof) and `token-*`
 * (css.syntax.expected-token). The contents of `token-eof-*` and `eof-*` have no end tag: the end of
 * the source is the end of the content. (With an end tag the reading would go on after `</style>`,
 * as `eof-end-tag` shows.)
 *
 * Not generated, because the reference is known to be wrong there (reported by the package): a
 * content that ends with a complete comment in a block (`p{/**\/`), and one that ends with `\` in the
 * name of an attribute selector (`p[\`).
 *
 *   node tools/lean-packages/17-styling-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-02');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');
const BEFORE = '<p>x</p>\n<style>';

/** @type {{ name: string, content: string, open: boolean, spec: string, code: string }[]} */
const cases = [];
/**
 * `open`: the content has no end tag.
 * @param {string} family @param {string} spec @param {string} code @param {boolean} open
 * @param {Record<string, string>} list
 */
const add = (family, spec, code, open, list) => {
	for (const [name, content] of Object.entries(list)) cases.push({ name: `${family}-${name}`, content, open, spec, code });
};

const IDENTIFIER = 'css.syntax.expected-identifier';
add('identifier', IDENTIFIER, 'css_expected_identifier', false, {
	at: '@ media { }',
	'at-nested': 'p { a: b; @{ } }',
	'hash-digit': 'p#1a { }',
	class: 'p. a { }',
	'class-minus-digit': '.-1a { }',
	pseudo: 'p:(x) { }',
	'pseudo-element': 'p::1x { }',
	attribute: 'p[ =x] { }',
	namespace: 'a|{ }',
	'any-namespace': '*|.x { }',
	'empty-list': '{ }',
	'trailing-comma': 'a, { }',
	'double-comma': 'a, , b { }',
	'arguments-empty': 'p:is( ) { }',
	'arguments-trailing-comma': 'p:not(a, ) { }',
	'start-digit': 'a > 1x { }',
	'percentage-without-sign': '50 { }',
	'nth-outside-arguments': '2n { }',
	'comment-after-compound': 'a/**/b { }',
	'arguments-not-closed': 'p:is(a { }',
	'closed-twice': 'p:is(a)) { }',
	semicolon: 'color: red;'
});
add('identifier', IDENTIFIER, 'css_expected_identifier', true, {
	'at-the-end': 'p { } @',
	'class-at-the-end': 'p.',
	'attribute-at-the-end': 'p[ ',
	'hash-at-the-end': 'a, p#',
	'pseudo-at-the-end': 'p:is(a:',
	'pseudo-element-at-the-end': 'p::',
	'namespace-at-the-end': 'a > b|',
	'comment-at-the-end': 'p/**/'
});

add('combinator', 'css.syntax.trailing-combinator', 'css_selector_invalid', false, {
	'child-block': 'a > { }',
	'plus-comma': 'a+,b { }',
	'tilde-parenthesis': 'p:is(a ~ ) { }',
	'column-block': '.a || { }',
	'second-selector': 'a, b > { }',
	'nested-rule': 'p { a: b; c + { } }',
	leading: '> { }',
	'leading-comma': 'p:has(> , a) { }',
	'two-combinators': 'a > + { }',
	'after-arguments': 'p:is(a) > , b { }'
});

add('empty', 'css.syntax.empty-declaration', 'css_empty_declaration', false, {
	semicolon: 'p { a: ; }',
	'end-of-block': 'p { a: b; c:}',
	comments: 'p { a: /* b */ /**/ ; }',
	'without-colon': 'p { a ; }',
	'single-hyphen': 'p { -x:; }',
	'at-rule-block': '@font-face { a:\n}',
	'before-brace': 'p { a; { } }'
});

const TOKEN_EOF = 'css.syntax.expected-token-eof';
add('token-eof', TOKEN_EOF, 'expected_token', true, {
	'comment-top': 'p { } /* x *',
	'comment-block': 'p { a: b; /* } ',
	'comment-value': 'p { a: b /* ; }',
	'comment-prelude': '@media /* x { }',
	'comment-selector': 'a /* , b { }',
	'comment-list': 'a, /* b { }',
	'comment-arguments': 'p:is(/* a) { }',
	block: 'p {',
	'block-after-declaration': 'p { a: b;',
	'block-after-rule': 'p { q { }',
	'at-rule-block': '@media x { p { }',
	'attribute-name': 'p[x',
	'attribute-quoted': 'p[x="y"',
	'attribute-flags': 'p[x=y i'
});

const EOF = 'css.syntax.unexpected-eof';
add('eof', EOF, 'unexpected_eof', true, {
	selector: 'p { } q.a',
	combinator: 'a >',
	'leading-combinator': '~',
	list: 'a,',
	'arguments-start': 'p:is(',
	arguments: 'p:is(a, b',
	'arguments-closed': 'p:is(a)',
	'attribute-closed': 'p[x]',
	prelude: '@media (a: b)',
	property: 'p { a',
	'property-colon': 'p { a:',
	value: 'p { a: b; c: d',
	string: 'p { a: "; } /* ',
	'string-in-prelude': "@import 'x\";",
	url: 'p { a: url( ; } /* ',
	'attribute-value-start': 'p[x=',
	'attribute-value': 'p[x=y',
	'attribute-value-quote': 'p[x="y\'] { }',
	'backslash-class': 'p.\\',
	'backslash-name': 'p\\',
	'backslash-at': '@x\\',
	'backslash-value': 'p { a: \\'
});
add('eof', EOF, 'unexpected_eof', false, { 'end-tag': 'p { a: b' });

add('token', 'css.syntax.expected-token', 'expected_token', false, {
	'at-rule': '@x }',
	'at-rule-nested': 'p { @media print }',
	'attribute-name': 'p[x "y"] { }',
	'attribute-value': 'p[x="y" !] { }',
	'attribute-flags': 'p[x=y i j] { }',
	declaration: 'p { a;b c { } }'
});

/** @type {{ code: string | null, reason?: string, at?: number }[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-code'], {
		input: JSON.stringify(cases.map((c) => ({ before: BEFORE, content: c.content + (c.open ? '' : '</style>\n') }))),
		encoding: 'utf8'
	})
);

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	if (results[k].code !== c.code) throw new Error(`${c.name}: the model says ${results[k].code} for ${c.content}`);
	const text = c.content.replace(/\s+/g, ' ').trim();
	files.set(`${c.name}/main.svelte`, `${BEFORE}${c.content}${c.open ? '' : '</style>\n'}`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-02.js from the Lean model of the syntax errors of
// style sheets (formal/lean/SvelteSyntax/Pkg17Styling02*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([c.spec])},
	description: ${JSON.stringify(`The content ${text}${c.open ? ', at the end of the source,' : ''} is rejected with ${c.code}`)},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(c.code)} }
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	for (const [name, text] of files) {
		if (!found.includes(name)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(path.join(OUT, name), 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of found) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length} tests`);
}
