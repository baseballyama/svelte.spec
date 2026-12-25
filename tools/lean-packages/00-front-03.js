#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-03) for the white space that the
 * productions with `_` and `__` match (sec-white-space-syntax, sec-white-space-tests) from the Lean
 * model of the syntax (formal/lean/SvelteSyntax, Pkg00Front03*.lean, Annex D.4).
 *
 * Every accepted case is a pair of components that differ only in white space. `svelte-model
 * white-space-runs` must say so: they have the same skeleton (theorem `sameSkeleton_sound`) and the
 * same abstract syntax up to positions (`same_meaning`), and, where every replaced run is in both
 * components and no style sheet precedes one, the hypotheses of `in_tags` hold
 * (`certified_sound`). [TS] of both components, which `in_tags` takes as given, must be the same,
 * and that which the reference's regular expression gives (`isTs`, `ts_quoted`). The test runs the second component. Its expected HTML is that of `render`
 * for the first one, so a reference that treats the two differently fails.
 *
 * In the texts below, `~` is a run that is one space in the first component, and `^` is a run that
 * is absent from it.
 *
 * The rejected cases have white space where an early error forbids it (`block_unexpected_character`)
 * or where it separates tokens in another way than `_` does; `check-unified` gives the code.
 *
 *   node tools/lean-packages/00-front-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { warningCodes } from '../lean-check/codes.js';
import { a11yCodes } from '../lean-check/a11y.js';
import { unifiedComponents } from '../lean-check/unified-run.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-00-front-03');
const check = process.argv.includes('--check');

/** @param {string} command @param {any} input */
const model = (command, input) =>
	JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

const IN_TAGS = 'notation.ws.in-tags';
const OPTIONAL = 'notation.ws.optional';
const LINES = 'notation.ws.line-terminators-in-tags';
const SAME = 'notation.tests.whitespace-insignificant';

/** The white space code points of the model. @type {number[]} */
const points = model('white-space', { from: 0, count: 0x110000 });
const hex = (/** @type {number} */ c) => c.toString(16).toUpperCase().padStart(4, '0');
const names = (/** @type {string} */ s) => (s === '' ? 'no white space' : Array.from(s, (c) => `U+${hex(/** @type {number} */ (c.codePointAt(0)))}`).join(' '));

const SCRIPT = `<script>\n\tlet xs = ['a', 'b'];\n</script>\n\n`;

/** One component with every place that notation.ws.in-tags names. The white space before `as` is in the
 *  match of @EachBlockExpression, not of `__` (sec-external-each-block-expression). */
const EVERYWHERE = `<script~lang="ts"~>
	let xs: string[] = ['a', 'b'];
</script~>

<p~class="k"~title~=~"t"~>{#if~xs~}<b~id=i~>if</b~>{:else~}no{/if~}</p~><br~/><p~>{#each~xs as~x~,~i~(x)~}<i>{~x~}{~i~}</i>{/each~}{#key~xs~}{@html~'h'~}{/key~}</p>
`;

/** The same with a style sheet: white space after its start tag name and in its end tag. */
const STYLE = `${SCRIPT}<p~>{xs}</p~>\n\n<style~>\n\t:global(p) { color: red; }\n</style~>\n`;

/** The constructs, with `~` and `^` wherever their productions use `__` and `_`. In legacy mode
 *  where the early error forbids white space after `{` in runes mode; `as` where `render` does not
 *  evaluate the construct: a component with the same HTML that it evaluates.
 *  @type {Record<string, { text: string, what: string, legacy?: boolean, as?: string }>} */
const CONSTRUCTS = {
	'start-tag': { text: '<p~class^=^"k"~title="t"^>x</p^>', what: 'a start tag and an end tag' },
	'self-closing': { text: '<br~class^=^"k"^/><hr^/>', what: 'a start tag with />' },
	'attribute-unquoted': { text: '<p~id^=^k~title^=^{xs[0]}^>x</p^>', what: 'unquoted attribute values' },
	shorthand: { text: '{#each xs as id}<p~{^id^}^>x</p^>{/each}', what: 'a shorthand attribute' },
	spread: { text: "<p~{^...{ title: 't' }^}^>x</p^>", what: 'a spread attribute', as: "<p title={'t'}>x</p>" },
	directive: { text: '<p~class:k^=^{xs}~class:off^=^{!xs}^>x</p^>', what: 'directives' },
	expression: { text: '<p>{^xs[0]^}</p>', what: 'an expression tag' },
	if: { text: '<p>{#if~!xs^}a{:else~if~xs^}b{^:else^}c{^/if^}</p>', what: 'the tags of an if block' },
	'if-else': { text: '<p>{#if~!xs^}a{^:else^}c{^/if^}</p>', what: 'an if block and its else tag' },
	each: { text: '<p>{#each~xs as~x^,^i^(^x^)^}<i>{x}{i}</i>{^:else^}no{^/each^}</p>', what: 'the tags of an each block' },
	key: { text: '<p>{#key~xs^}<i>k</i>{^/key^}</p>', what: 'the tags of a key block' },
	await: { text: '<p>{#await~xs~then~v^}<i>{v}</i>{^/await^}</p>', what: 'the tags of an await block' },
	snippet: { text: '{#snippet~s^(a)^}<u>{a}</u>{^/snippet^}<p>{@render~s(1)^}</p>', what: 'a snippet and a render tag' },
	html: { text: "<p>{@html~'h'^}</p>", what: 'an HTML tag' },
	const: { text: '<p>{#if xs}{@const~y^=^xs[1]^}{y}{/if}</p>', what: 'a const tag' },
	attach: { text: '<p~{@attach~() => {}^}^>x</p^>', what: 'an attachment' },
	'if-legacy': { text: '<p>{^#if~!xs^}a{^:else~if~xs^}b{^/if^}</p>', what: 'the opening tags of an if block in legacy mode', legacy: true },
	'key-legacy': { text: '<p>{^#key~xs^}<i>k</i>{^/key^}</p>', what: 'the opening tag of a key block in legacy mode', legacy: true },
	'html-legacy': { text: "<p>{^@html~'h'^}</p>", what: 'an HTML tag in legacy mode', legacy: true },
	'const-legacy': { text: '<p>{#if xs}{^@const~y^=^xs[1]^}{y}{/if}</p>', what: 'a const tag in legacy mode', legacy: true }
};

/** The runs of the second component. @type {Array<[string, string, string[]]>} */
const RUNS = [
	['one', ' ', []],
	['many', '     ', []],
	['mixed', '\t \u3000\u00a0', [IN_TAGS]],
	['lf', '\n', [LINES]],
	['crlf', '\r\n\t', [LINES]],
	['cr', '\r', [LINES]],
	['ls', '\u2028', [LINES, IN_TAGS]],
	['ps', ' \u2029\u2029 ', [LINES, IN_TAGS]]
];

/** @typedef {{ name: string, spec: string[], description: string, text: string, run: string, legacy?: boolean, as?: string, certified: boolean }} Pair */
/** @type {Pair[]} */
const PAIRS = [
	...points.map((c) => ({
		name: `in-tags-${hex(c).toLowerCase()}`,
		spec: [IN_TAGS, SAME, ...([0xa, 0xd, 0x2028, 0x2029].includes(c) ? [LINES] : [])],
		description: `U+${hex(c)} is the same as a space between the parts of tags, in start tags, in end tags and in the start tag of a TypeScript script`,
		text: EVERYWHERE,
		run: String.fromCodePoint(c),
		certified: true
	})),
	...points.map((c) => ({
		name: `style-${hex(c).toLowerCase()}`,
		spec: [IN_TAGS, SAME],
		description: `U+${hex(c)} is the same as a space in the start tag and the end tag of a style element`,
		text: STYLE,
		run: String.fromCodePoint(c),
		certified: false
	})),
	...Object.entries(CONSTRUCTS).flatMap(([k, { text, what, legacy, as }]) =>
		RUNS.map(([r, run, spec]) => ({
			name: `${k}-${r}`,
			spec: [OPTIONAL, SAME, ...spec],
			description: `${names(run)} wherever white space may appear does not change ${what}`,
			text: `${SCRIPT}${text}\n`,
			run,
			legacy,
			as,
			certified: false
		}))
	)
];

/** The two components, and their pieces as `white-space-runs` reads them. @param {Pair} c */
function expand(c) {
	const parts = c.text.split(/([~^])/);
	const at = (/** @type {string} */ tilde, /** @type {string} */ caret) => parts.map((p) => (p === '~' ? tilde : p === '^' ? caret : p)).join('');
	const cps = (/** @type {string} */ s) => Array.from(s, (x) => /** @type {number} */ (x.codePointAt(0)));
	return {
		first: at(' ', ''),
		second: at(c.run, c.run),
		// the white space at the end of a source text is removed (sec-source-preprocessing)
		pieces: c.text.trimEnd().split(/([~^])/).flatMap((/** @type {string} */ p) => (p === '~' ? [{ a: [32], b: cps(c.run) }] : cps(p).map((x) => ({ c: x }))))
	};
}

const pairs = PAIRS.map((c) => ({ ...c, ...expand(c) }));
for (const [i, o] of model('white-space-runs', { items: pairs.map((c) => ({ first: astItem(c.first), second: astItem(c.second), ...(c.certified ? { pieces: c.pieces } : {}) })) }).entries()) {
	const c = pairs[i];
	if (!o.runs) throw new Error(`${c.name}: the model does not match the first component`);
	if (!o.sameSkeleton || !o.sameMeaning) throw new Error(`${c.name}: the model says that the components differ: ${JSON.stringify(o)}`);
	const ts = [astItem(c.first).ts, astItem(c.second).ts];
	if (o.ts[0] !== ts[0] || o.ts[1] !== ts[1] || ts[0] !== ts[1]) throw new Error(`${c.name}: [TS] is ${o.ts} in the model and ${ts} in the reference`);
	if (c.certified && o.certified !== true) throw new Error(`${c.name}: the hypotheses of in_tags do not hold`);
}

// IsTypeScriptSource of the model is that of the reference where white space matters to it: after an
// unquoted value and after `lang=`, and with other attributes, comments and more scripts (Pkg00Front03Ts)
const TS = [...points.map((c) => String.fromCodePoint(c)), '', '\r\n\t'].flatMap((w) =>
	[
		`<script lang=ts${w}>`,
		`<script lang=ts${w}module>`,
		`<script lang=${w}"ts">`,
		`<script${w}lang='ts'${w}module${w}>`,
		`<script generics="T extends { a: '>' }"${w}lang="ts"${w}>`,
		`<script a=b${w}lang="ts"${w}c=d${w}>`,
		`<script lang="js"${w}></script><script lang="ts">`,
		`<!-- <script${w}lang="ts"> --><script${w}lang="js">`,
		`<!-- <script${w}lang="js"> --><script${w}lang="ts">`,
		`<p${w}>x</p${w}><script${w}data-lang="ts">`,
		`<script${w}lang="ts'${w}>`
	].map((t) => `${t}</script>`)
);
const tsOf = model('white-space-runs', { items: TS.map((source) => ({ first: { source }, second: { source } })) });
for (const [i, source] of TS.entries()) {
	if (tsOf[i].ts[0] !== astItem(source).ts) throw new Error(`[TS] of ${JSON.stringify(source)} is ${tsOf[i].ts[0]} in the model`);
}

/** White space where the construct has an early error, or that `_` does not match.
 *  @type {Array<{ name: string, spec: string[], description: string, source: string, runes: boolean }>} */
const FORBIDDEN = Object.entries({
	if: ['{ #if 1}a{/if}', 'before #if', true],
	'else-if': ['{#if 1}a{ :else if 2}b{/if}', 'before :else if', true],
	each: ['{ #each [1] as x}{x}{/each}', 'before #each', true],
	'each-legacy': ['{ #each [1] as x}{x}{/each}', 'before #each in legacy mode', false],
	key: ['{ #key 1}a{/key}', 'before #key', true],
	await: ['{ #await 1 then x}{x}{/await}', 'before #await', true],
	then: ['{#await 1}a{ :then x}{x}{/await}', 'before :then with a pattern', true],
	catch: ['{#await 1}a{ :catch x}{x}{/await}', 'before :catch with a pattern', true],
	snippet: ['{ #snippet s()}a{/snippet}', 'before #snippet', true],
	html: ["{ @html 'a'}", 'before @html', true],
	render: ['{#snippet s()}a{/snippet}{ @render s()}', 'before @render', true],
	'render-legacy': ['{#snippet s()}a{/snippet}{ @render s()}', 'before @render in legacy mode', false],
	const: ['{#if 1}{ @const x = 1}{x}{/if}', 'before @const', true]
}).flatMap(([k, [source, where, runes]]) =>
	[' ', '\n', '\u3000'].map((c) => ({
		name: `forbidden-${k}-${hex(/** @type {number} */ (c.codePointAt(0))).toLowerCase()}`,
		spec: [SAME, OPTIONAL],
		description: `${names(c)} is an early error ${where}`,
		source: `${/** @type {string} */ (source).replace(/\{ (?=[#:@])/, `{${c}`)}\n`,
		runes: /** @type {boolean} */ (runes)
	}))
);
const checked = await unifiedComponents(
	FORBIDDEN.map((c) => ({ source: c.source, co: { runes: c.runes }, filename: 'main.svelte' })),
	{ warnings: warningCodes(ROOT), a11y: a11yCodes(path.join(ROOT, 'formal/lean')) }
);
const codeOf = (/** @type {any} */ r) => r.syntax?.code ?? r.out?.diagnostics.find((/** @type {any} */ d) => d.severity === 'error')?.code;

/**
 * The fragment of `ast` as `render` reads it: the parameters of a snippet are the text between the
 * parentheses, which `ast` includes (@SnippetParameters matches them).
 * @param {any} value
 * @returns {any}
 */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const text = out.snippetBlock?.b.parameters.text;
	if (text !== undefined) out.snippetBlock.b.parameters.text = text.replace(/^\((.*)\)$/s, '$1');
	return out;
}

const firsts = await runAst(pairs.map((c) => astItem(c.as ? `${SCRIPT}${c.as}\n` : c.first)), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });

const header = `// Generated by tools/lean-packages/00-front-03.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front03*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @param {string} name @param {string} source @param {string[]} spec @param {string} description @param {string} expect */
function add(name, source, spec, description, expect) {
	if (files.has(`${name}/test.js`)) throw new Error(`two cases are named ${name}`);
	files.set(`${name}/main.svelte`, source);
	files.set(
		`${name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

for (const [i, c] of pairs.entries()) {
	const o = firsts[i];
	if (!o.ok) throw new Error(`${c.name}: the model rejects the first component (${o.error?.code})`);
	const r = model('render', { main: 'Main', components: [{ name: 'Main', props: [], fragment: forRender(o.component.fragment) }], steps: [[['xs', "['a', 'b']"]]] });
	const html = r.steps?.[0]?.html;
	if (typeof html !== 'string') throw new Error(`${c.name}: ${JSON.stringify(r).slice(0, 600)}`);
	// `render` writes every element with an end tag; the HTML of a void element has none
	const text = html.replace(/<\/[bh]r>/g, '');
	add(c.name, c.second, c.spec, c.description, `kind: 'runtime',\n\tcompileOptions: { runes: ${!c.legacy} },\n\thtml: ${JSON.stringify(text)}`);
}
for (const [i, c] of FORBIDDEN.entries()) {
	const code = codeOf(checked[i]);
	if (code !== 'block_unexpected_character') throw new Error(`${c.name}: the model says ${JSON.stringify(checked[i].syntax ?? checked[i].out)}`);
	add(c.name, c.source, c.spec, c.description, `kind: 'compile-error',\n\tcompileOptions: { runes: ${c.runes} },\n\terror: { code: ${JSON.stringify(code)} }`);
}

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
console.log(`${files.size / 2} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
