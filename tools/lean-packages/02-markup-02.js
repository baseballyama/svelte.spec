#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-02) for the decoding of character
 * references (sec-character-references), the work package 02-markup-02, from the Lean models of the
 * syntax and of rendering (formal/lean/SvelteSyntax/Pkg02Markup02*.lean,
 * formal/lean/SvelteRender/Pkg02Markup02*.lean, Annex D.4 and D.6).
 *
 * Each case is a component. `svelte-model charref` gives, for every element of its abstract syntax
 * (`Build.construct`), the values of its texts and attributes, and the source text of the
 * expressions among them; a test compares them with the DOM. The JavaScript expressions of the cases
 * are evaluated here, with `e` = ''. The same references are put in static text and values, which
 * the implementation may leave to the host HTML parser, and next to the expression chunk `{e}`, where
 * it decodes them.
 *
 * The command also evaluates `tableOk`, the assumption of the theorems about the named character
 * reference table, on the table that it receives (the names of the HTML standard, tools/lean-syntax/
 * front.js), and gives the code points of the values 128 to 159; the script stops unless the first is
 * true and the second are those of the windows-1252 decoder of the host.
 *
 * References whose result is implementation-defined (values 0, surrogates, above 0x10FFFF, and 10 in
 * text; Annex E) are not in the cases. The cases `two-code-points` and `planes` have static text on
 * the client only: elsewhere the reference has the defects sec-annex-f-charref-two and
 * sec-annex-f-charref-planes, whose tests are 02-markup/charref-named-two-code-points and
 * 02-markup/charref-supplementary-other-planes. The case `raw-text` has no `style` or `script` element
 * inside SVG or MathML: the reference writes its text unescaped, and the HTML parser decodes references
 * in foreign content. No case has a text-only value next to a spread attribute: the reference escapes
 * it twice on the server (sec-annex-f-server-double-escape).
 *
 *   node tools/lean-packages/02-markup-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, BIN, namedReferences } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-02-markup-02');
const check = process.argv.includes('--check');

const NAMED = 'text.charref.named';
const LEGACY = 'text.charref.named-without-semicolon';
const ATTR = 'text.charref.attribute-without-semicolon';
const DECIMAL = 'text.charref.decimal';
const HEX = 'text.charref.hex';
const UNKNOWN = 'text.charref.unknown';
const LF = 'text.charref.attribute-line-feed';
const W1252 = 'text.charref.windows-1252';
const NONE = 'text.charref.no-other-decoding';
const AREA = 'markup.textarea.decoding';
const EVAL = 'attr.eval.text';

/**
 * @typedef {{ name: string, spec: string[], description: string, source: string,
 *   modes?: string[], preserveComments?: boolean, child?: string }} Case
 */

const SCRIPT = `<script>\n\tlet { e = '' } = $props();\n</script>\n\n`;

/** The references in text: static, and next to an expression. */
const text = (/** @type {string[]} */ raws) =>
	SCRIPT + raws.map((r) => `<p>[${r}]</p>\n<p>[${r}]{e}</p>\n`).join('');
/** The references in attribute values: quoted, single-quoted and unquoted, and next to an expression. */
const attr = (/** @type {string[]} */ raws) =>
	SCRIPT +
	raws
		.map((r) => {
			const unquoted = /[\s"'=<>`]/.test(r) ? '' : ` data-c=[${r}]`;
			return `<p title="[${r}]" data-a='[${r}]'${unquoted} data-d="[${r}]{e}"></p>\n`;
		})
		.join('');
/** The references in the content of a textarea with an expression. */
const area = (/** @type {string[]} */ raws) =>
	SCRIPT + raws.map((r) => `<textarea>[${r}]{e}[${r}]</textarea>\n`).join('');

const refs = await namedReferences();
/** The names with one code point, without `NewLine;` in text (see the header). */
const one = refs.one.map(([n]) => n);
const semi = one.filter((n) => n.endsWith(';') && n !== 'NewLine;');
const legacy = one.filter((n) => !n.endsWith(';'));

const DEC = ['&#65;', '&#65', '&#0065;', '&#233;', '&#8364;x', '&#8364x', '&#55295;', '&#57344;', '&#65533;', '&#128512;', '&#127;', '&#160;', '&#38;amp;', '&#38;#65;'];
const HEXS = ['&#x41;', '&#X41;', '&#x41', '&#x0041;', '&#xe9;', '&#XE9;', '&#x20AC;x', '&#x20acx', '&#xD7FF;', '&#xE000;', '&#x1F600;', '&#x1f600;', '&#x2FA1D;', '&#x26;lt;'];
const UNK = ['&', '&;', '& amp;', '&foo;', '&foo', '&Amp;', '&aMP', '&eacut;', '&#', '&#;', '&#a;', '&#x', '&#x;', '&#xg;', '&#Xz', '&#-1;', '&&', '&&amp;', '&#&#65;', '&1', '&_amp;'];
const C1 = Array.from({ length: 32 }, (_, i) => 128 + i);

/** @type {Case[]} */
const CASES = [
	{ name: 'named-text', spec: [NAMED], description: 'Every named character reference with one code point, in text', source: text([semi.map((n) => `&${n}`).join('|')]) },
	{ name: 'named-attribute', spec: [NAMED], description: 'Every named character reference with one code point, in attribute values', source: attr([semi.map((n) => `&${n}`).join('|')]) },
	{ name: 'named-followed', spec: [NAMED], description: 'A named character reference followed by an alphanumeric, `=`, `;` or another reference, in text', source: text(['&amp;x', '&amp;=', '&amp;;', '&amp;amp;', '&copy;&copy;', '&notin;', '&nbsp;1', '&Afr;&bopf;']) },
	{ name: 'named-followed-attribute', spec: [NAMED], description: 'A named character reference followed by an alphanumeric, `=`, `;` or another reference, in attribute values', source: attr(['&amp;x', '&amp;=', '&amp;;', '&amp;amp;', '&copy;&copy;', '&notin;', '&nbsp;1', '&quot;&apos;', '&Afr;&bopf;']) },
	{ name: 'named-two-code-points', spec: [NAMED], description: 'Every named character reference with two code points, in static text (client only: see sec-annex-f-charref-two)', source: `<p>[${refs.two.map(([n]) => `&${n}`).join('|')}]</p>\n`, modes: ['client'] },
	{ name: 'legacy-text', spec: [LEGACY], description: 'Every named character reference without `;`, followed by a `|`, in text', source: text([legacy.map((n) => `&${n}`).join('|')]) },
	{ name: 'legacy-text-letter', spec: [LEGACY], description: 'Every named character reference without `;` followed by a letter, in text', source: text([legacy.map((n) => `&${n}Z`).join('|')]) },
	{ name: 'legacy-text-digit', spec: [LEGACY], description: 'Every named character reference without `;` followed by a digit, in text', source: text([legacy.map((n) => `&${n}0`).join('|')]) },
	{ name: 'legacy-text-other', spec: [LEGACY], description: 'A named character reference without `;` followed by `=`, `_`, `&` and a longer name, in text', source: text(['&amp=', '&copy_', '&lt&gt', '&notit;', '&notin', '&notin;', '&ampamp;', '&centerdo;', '&frac123']) },
	{ name: 'legacy-attribute-letter', spec: [ATTR, EVAL], description: 'Every named character reference without `;` followed by a letter, in attribute values', source: attr([legacy.map((n) => `&${n}Z`).join('|')]) },
	{ name: 'legacy-attribute-digit', spec: [ATTR, EVAL], description: 'Every named character reference without `;` followed by a digit, in attribute values', source: attr([legacy.map((n) => `&${n}0`).join('|')]) },
	{ name: 'legacy-attribute-equals', spec: [ATTR, EVAL], description: 'Every named character reference without `;` followed by `=`, in attribute values', source: attr([legacy.map((n) => `&${n}=1`).join('|')]) },
	{ name: 'legacy-attribute-underscore', spec: [ATTR, EVAL], description: 'Every named character reference without `;` followed by `_`, in attribute values', source: attr([legacy.map((n) => `&${n}_`).join('|')]) },
	{ name: 'legacy-attribute-decoded', spec: [NAMED, EVAL], description: 'Every named character reference without `;` followed by a `|`, in attribute values', source: attr([legacy.map((n) => `&${n}`).join('|')]) },
	{ name: 'legacy-attribute-other', spec: [ATTR, EVAL], description: 'Names without `;` in attribute values that look like the parameters of a URL', source: `<a href="?a=1&copy=2&amp;b=3&ampc&amp_&amp-&lt&amp">x</a>\n<a href='&notit;&notin;&not;&not'>x</a>\n<a href=?x&ltx&reg>x</a>\n` },
	{ name: 'decimal-text', spec: [DECIMAL], description: 'Decimal character references with and without `;`, in text', source: text(DEC) },
	{ name: 'decimal-attribute', spec: [DECIMAL, EVAL], description: 'Decimal character references with and without `;`, in attribute values', source: attr(DEC) },
	{ name: 'hex-text', spec: [HEX], description: 'Hexadecimal character references in both cases, with and without `;`, in text', source: text(HEXS) },
	{ name: 'hex-attribute', spec: [HEX, EVAL], description: 'Hexadecimal character references in both cases, with and without `;`, in attribute values', source: attr(HEXS) },
	{ name: 'planes', spec: [DECIMAL, HEX], description: 'Numeric character references above U+2FFFF, in static text (client only: see sec-annex-f-charref-planes)', source: `<p>[&#x30EDD;|&#x40000;|&#xF0001;|&#x10FFFD;|&#200413;|&#1114109;]</p>\n`, modes: ['client'] },
	{ name: 'unknown-text', spec: [UNKNOWN], description: 'An `&` that starts no character reference, in text', source: text(UNK) },
	{ name: 'unknown-attribute', spec: [UNKNOWN, EVAL], description: 'An `&` that starts no character reference, in attribute values', source: attr(UNK) },
	{ name: 'line-feed-attribute', spec: [LF, EVAL], description: 'Every form of a reference to U+000A, in attribute values', source: attr(['&#10;', '&#10', '&#010;', '&#xA;', '&#xa', '&#X00A;', '&NewLine;', 'a&#10;&#10;b', '&NewLine;1']) },
	{ name: 'windows-1252-text', spec: [W1252], description: 'Every numeric character reference from 128 to 159, in text', source: text([C1.map((n) => `&#${n};`).join('|'), C1.map((n) => `&#x${n.toString(16)}`).join('|')]) },
	{ name: 'windows-1252-attribute', spec: [W1252, EVAL], description: 'Every numeric character reference from 128 to 159, in attribute values', source: attr([C1.map((n) => `&#${n}`).join('|'), C1.map((n) => `&#X${n.toString(16).toUpperCase()};`).join('|')]) },
	{ name: 'expression-text', spec: [NONE], description: 'Character references in the strings, templates and comments of expression tags are not decoded', source: `<p>[&amp;{'&amp;&#65;&lt;'}&amp;{\`&copy\` + /* &gt; */ "&#x41;"}]</p>\n{#if '&amp;'.length === 5}\n\t<p>[{'&lt;'}]</p>\n{/if}\n{#each ['&nbsp;'] as x}\n\t<p>[{x}]</p>\n{/each}\n` },
	{ name: 'expression-attribute', spec: [NONE], description: 'Character references in the expressions of attribute values are not decoded', source: `<p title={'&amp;&#65;'} data-a="&amp;{'&amp;'}&lt;{\`&#10;\`}" data-b="{'&copy'}"></p>\n` },
	{ name: 'raw-text', spec: [NONE], description: 'Character references in nested script and style elements are not decoded', source: `<div><script type="&amp;text">a &amp; &#65; &lt</script></div>\n<div><style data-a="&amp;">p::after { content: "&amp;&#65;"; }</style></div>\n` },
	{ name: 'comment', spec: [NONE], description: 'Character references in a preserved comment are not decoded (client only: server output of comments is implementation-defined)', source: `<div>&amp;<!--&amp;&#65;&lt--></div>\n`, modes: ['client'], preserveComments: true },
	{ name: 'textarea', spec: [AREA], description: 'The texts of a textarea with an expression are decoded as attribute values', source: area(['&amp;', '&ampx', '&amp=', '&copy_', '&copy', '&notin;', '&#65;', '&#x41', '&#128;', 'a&#10;b', '&foo;', '&', '&#;', '&lt;/textarea&gt;']) },
	{ name: 'textarea-expression', spec: [AREA, NONE], description: 'The expressions of a textarea are not decoded, and its texts are, before, between and after them', source: `<textarea>{'&amp;'}</textarea>\n<textarea>&lt{'&lt'}&lt1{'&lt1'}&lt;</textarea>\n<textarea>a{''}&ampb{''}</textarea>\n{#if true}\n\t<textarea>&regx{1}&reg</textarea>\n{/if}\n` },
	{ name: 'static-values', spec: [EVAL], description: 'Text-only attribute values of elements in the template, in blocks and in SVG, and of svelte:element', source: `<p title="a &amp; b" lang="&quot;" data-empty="" data-c='"&#39;"'></p>\n{#key 1}\n\t<a href="/?a&ltb&amp;c">x</a>\n\t<svg viewBox="&#48; 0 1 1"><path d="M0&#32;0"></path></svg>\n{/key}\n<svelte:element this={'p'} title="&copy; &copyx"></svelte:element>\n` },
	{ name: 'static-class-style', spec: [EVAL], description: 'Text-only `class` and `style` attribute values, also of svelte:element', source: `<p class="a&amp;b c&copyd &lt;" style="--x: &quot;1&quot;"></p>\n<svelte:element this={'p'} class="&amp;x &ampy"></svelte:element>\n` },
	{ name: 'text-places', spec: [NAMED, LEGACY, DECIMAL, HEX, UNKNOWN, W1252], description: 'The text of every kind of block, of a snippet, of svelte:element and beside elements is decoded', source: `{#if true}\n\t<p>&amp;&lt1</p>\n{/if}\n{#if false}{:else if false}{:else}\n\t<p>&#65&foo;</p>\n{/if}\n{#each [1] as _}\n\t<p>&#x42;&gt</p>\n{/each}\n{#each [] as _}{:else}\n\t<p>&#128;&copyx</p>\n{/each}\n{#key 1}\n\t<p>&nbsp;&</p>\n{/key}\n{#snippet s()}\n\t<p>&eacute;&#xg;</p>\n{/snippet}\n{@render s()}\n<svelte:element this={'p'}>&ouml;&notit;</svelte:element>\n<p>&lt;<b>&gt;</b>&amp;amp;</p>\n` },
	{ name: 'component-prop', spec: [EVAL], description: 'A text-only attribute value of a component is the decoded String', source: `<script>\n\timport Child from './Child.svelte';\n</script>\n\n<Child a="&amp;&ampx&#10;&foo;" />\n<Child a='&lt;b&gt;' />\n<Child a=&copy;&copy1 />\n<Child a="" />\n`, child: `<script>\n\tlet { a } = $props();\n</script>\n\n<b title={typeof a + ':' + a}></b>\n` }
];

const out = JSON.parse(
	execFileSync(BIN, ['charref'], {
		input: JSON.stringify({ namedReferences: refs.one, namedReferencesTwo: refs.two, items: CASES.map((c) => astItem(c.source)) }),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);
if (out.error) throw new Error(out.error);
if (out.tableOk !== true) throw new Error('the named character reference table does not satisfy `tableOk`');
const decoder = new TextDecoder('windows-1252');
for (const [i, cp] of out.windows1252.entries()) {
	const host = decoder.decode(Uint8Array.of(128 + i)).codePointAt(0);
	if (host !== cp) throw new Error(`windows-1252 ${128 + i}: the model gives ${cp}, the host ${host}`);
}

/** The String of a value: its texts, and its expressions evaluated with `e` = ''. */
const join = (/** @type {Array<{ text?: string, js?: string }>} */ parts) =>
	parts.map((p) => p.text ?? String(new Function('e', 'x', `return (${p.js})`)('', '&nbsp;'))).join('');

const header = `// Generated by tools/lean-packages/02-markup-02.js from the Lean models of the syntax and of
// rendering (formal/lean, Pkg02Markup02*.lean, Annex D.4 and D.6). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** A String as a JavaScript literal with only ASCII code points. */
const literal = (/** @type {any} */ v) =>
	JSON.stringify(v, null, '\t').replace(/[\u007f-\uffff]/g, (c) => `\\u${c.charCodeAt(0).toString(16).padStart(4, '0')}`);

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of CASES.entries()) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases ${c.name}`);
	const elements = out.items[i];
	if (!elements) throw new Error(`${c.name}: the model does not match the source text`);
	/** [tag, attributes, text or null, data of the comments] */
	const expected = elements.map((/** @type {any} */ el) =>
		el.name === 'Child'
			? ['b', { title: `string:${join(el.attributes.a)}` }, null, []]
			: [
					el.name === 'svelte:element' ? 'p' : el.name,
					Object.fromEntries(Object.entries(el.attributes).filter(([k]) => k !== 'this').map(([k, v]) => [k, join(/** @type {any} */ (v))])),
					el.children.length ? join(el.children) : null,
					el.comments
				]
	);
	const server = !c.modes || c.modes.includes('server');
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.child) files.set(`${c.name}/Child.svelte`, c.child);
	files.set(
		`${c.name}/test.js`,
		`${header}
/** Each element: its name, attributes, text (or null) and comments. */
const expected = ${literal(expected)};

/**
 * @param {ParentNode} root
 * @param {typeof import('node:assert/strict')} assert
 */
function check(root, assert) {
	const elements = [...root.querySelectorAll('*')];
	assert.deepEqual(elements.map((el) => el.localName), expected.map((x) => x[0]));
	for (const [i, el] of elements.entries()) {
		const [name, attributes, text, comments] = /** @type {[string, Record<string, string>, string | null, string[]]} */ (expected[i]);
		for (const [k, v] of Object.entries(attributes)) assert.equal(el.getAttribute(k), v, \`\${name} \${k}\`);
		if (text !== null) {
			const actual = name === 'textarea' ? /** @type {HTMLTextAreaElement} */ (el).value : [...el.childNodes].filter((n) => n.nodeType === 3).map((n) => n.nodeValue).join('');
			assert.equal(actual, text, name);
		}
		const data = [...el.childNodes].filter((n) => n.nodeType === 8).map((n) => n.nodeValue);
		for (const c of comments) assert.ok(data.includes(c), \`the comment \${c}\`);
	}
}

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
${c.modes ? `\tmodes: ${JSON.stringify(c.modes)},\n` : ''}	compileOptions: { runes: true${c.preserveComments ? ', preserveComments: true' : ''} },
	test: ({ target, assert }) => check(target, assert)${
		server
			? `,
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		check(root, assert);
	}`
			: ''
	}
});
`
	);
}

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, content] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === content) continue;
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
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
