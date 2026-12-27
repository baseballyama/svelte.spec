#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-16) for
 * notation.tests.whitespace-insignificant from the Lean models (formal/lean/SvelteStatic/Pkg00Front16*.lean,
 * Annex D.5): two components that differ only in the white space matched by `_` and `__` have the same
 * observable behavior.
 *
 * Every accepted case is a pair of components. `svelte-model white-space-behavior` must say that the two
 * differ only in white space and have the same [TS], and must give the same outputs for both (theorem
 * `behaviors_same`): the DOM of every step, the server output with its hydration, and the analysis of
 * the style sheet. `check-unified` with `check-ignores`, `check-events`, `check-attrs` and `check-structure` must give
 * the same diagnostics for both (`whitespace_insignificant`, `ignores_insignificant`). The
 * test renders both components side by side on the client, on the server and by hydration, and expects from
 * each the HTML, the compile warnings and the style properties that the model gives for the first one, so a
 * reference that treats the two differently fails.
 *
 * In the texts below, `·` is a run that is one space in the first component (`__`), and `‿` is a run
 * that is absent from it (`_`).
 *
 * The rejected cases are the second components of pairs that both have the same error, and components with white
 * space where the early error `block_unexpected_character` forbids it.
 *
 * The tests of package 00-front-03 have each construct and each white space code point on its own.
 *
 *   node tools/lean-packages/00-front-16.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, BIN } from '../lean-syntax/front.js';
import { warningCodes } from '../lean-check/codes.js';
import { a11yCodes } from '../lean-check/a11y.js';
import { unifiedComponents } from '../lean-check/unified-run.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-00-front-16');
const check = process.argv.includes('--check');
const SPEC = 'notation.tests.whitespace-insignificant';

/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** The white space of the second components; `css` is that in the content of a style element, where a code point
 *  above U+007F after a name is a part of the name (sec-style-sheet-syntax-identifiers).
 *  @type {Record<string, { run: string, css?: string, what: string }>} */
const RUNS = {
	space: { run: '  ', what: 'two spaces' },
	lines: { run: '\r\n\t', what: 'a line terminator and a tab' },
	other: { run: '\u3000\u2028\u00a0', css: '\f\t', what: 'U+3000, U+2028 and U+00A0' }
};

/**
 * A component; `steps` are the values of the names of its script, at first and after each click on its button.
 * @typedef {{ text: string, what: string, steps: Array<Array<[string, string]>>, runes?: boolean, runs?: string[] }} Case
 */

/** @type {Record<string, Case>} */
const CASES = {
	markup: {
		what: 'attributes, directives and expression tags',
		steps: [
			[['n', '0'], ['up', "'up'"], ['id', "'i'"]],
			[['n', '1'], ['up', "'up'"], ['id', "'i'"]]
		],
		text: `<script·>
	let n = $state(0);
	let id = 'i';
	const up = () => n++;
</script‿>
<button·onclick‿=‿{up}‿>{‿n‿}</button‿><p·{‿id‿}·title‿=‿"t{‿n‿}"·lang‿=‿en·class:on‿=‿{n > 0}·data-x‿=‿{"v"}‿>a<br‿/>b<input·disabled·value‿=‿'v'‿></p‿>
`
	},
	blocks: {
		what: 'blocks and special tags',
		steps: [
			[['n', '0'], ['up', "'up'"], ['xs', "['a', 'b']"]],
			[['n', '1'], ['up', "'up'"], ['xs', "['a', 'b']"]]
		],
		text: `<script>
	let n = $state(0);
	let xs = ['a', 'b'];
	const up = () => n++;
</script>
<button onclick={up}>+</button>{#snippet·s‿(v)‿}<u>{v}</u>{‿/snippet‿}{#if·n > 0‿}<b>{n}</b>{:else·if·n < 0‿}neg{‿:else‿}<i>zero</i>{‿/if‿}{#each·xs as·x‿,‿i‿(‿x‿)‿}{@const·y‿=‿x + i‿}<s>{y}</s>{‿:else‿}none{‿/each‿}{#each·[] as·x‿}{x}{‿:else‿}<s>none</s>{‿/each‿}{#key·n‿}<em>k</em>{‿/key‿}{@html·'h'‿}{@render·s(n)‿}
`
	},
	typescript: {
		what: 'a component with TypeScript',
		steps: [[['n', '1'], ['t', "'t'"]]],
		text: `<script·lang="ts"·>
	let n: number = 1;
	let t: string = 't';
</script‿>
{#snippet·s‿(v)‿}<b>{v}</b>{‿/snippet‿}<p·title‿=‿{t}‿>{@render·s(n)‿}</p‿>
`
	},
	legacy: {
		what: 'legacy mode, where the opening tags may have white space after the {',
		runes: false,
		steps: [
			[['n', '0'], ['up', "'up'"], ['xs', "['a']"]],
			[['n', '1'], ['up', "'up'"], ['xs', "['a']"]]
		],
		text: `<script>
	let n = 0;
	let xs = ['a'];
	const up = () => n++;
</script>
<button onclick‿=‿{up}‿>+</button>{‿#if·n > 0‿}<b>{n}</b>{‿:else·if·n < 0‿}neg{‿:else‿}<i>zero</i>{‿/if‿}{#each·xs as·x‿}{‿@const·y‿=‿x + n‿}<s>{y}</s>{‿/each‿}{‿#key·n‿}<em>k</em>{‿/key‿}{‿@html·'h'‿}
`
	},
	warnings: {
		what: 'the warnings of the markup and of unused selectors',
		steps: [[]],
		text: `<svelte:options·runes‿=‿{true}‿/>
<img·src‿=‿"a.png"‿><p·tabindex‿=‿"0"·role‿=‿"note"‿>x</p‿><!-- svelte-ignore a11y_missing_attribute --><img·src‿=‿"b.png"‿/><div‿/>
<style·>
	p‿,‿b‿>‿i { color: red; }
	.x·em { color: red; }
</style‿>
`
	},
	ignores: {
		what: 'the svelte-ignore comments before a script, in a script and in the markup',
		steps: [[['a', "'s'"], ['b', "'s'"], ['f', "'f'"], ['g', "'g'"]]],
		text: `<!-- svelte-ignore perf_avoid_nested_class -->
<script·module·>
	const f = () => () => { class A {} return A; };
</script‿>

<!-- the comment before the first script ends here -->
<script·>
	let n = $state('s');
	// svelte-ignore state_referenced_locally
	let a = n;
	let b = n;
	const g = () => () => { n = 't'; class B {} return B; };
</script‿>
<p·title‿=‿{a}‿>{b}</p‿><!-- svelte-ignore a11y_missing_attribute --><img·class:on‿=‿{a}‿><img‿>
`
	},
	directives: {
		what: 'directives, await blocks and svelte:element',
		steps: [
			[['n', '1'], ['up', "'up'"], ['tag', "'b'"], ['act', "'act'"]],
			[['n', '2'], ['up', "'up'"], ['tag', "'b'"], ['act', "'act'"]]
		],
		text: `<script·>
	let n = $state(1);
	let tag = 'b';
	const up = () => n++;
	const act = () => {};
</script‿>
<button·onclick‿=‿{up}‿>+</button‿><p·style:color‿=‿"red"·use:act·class:big‿=‿{n > 1}‿>{n}</p‿>{#await·n‿}wait{:then·v‿}<i>{v}</i>{:catch·e‿}{e}{‿/await‿}<svelte:element·this‿=‿{tag}·title‿=‿'t'‿>x</svelte:element‿>
`
	},
	styles: {
		what: 'the selectors of a style sheet',
		steps: [[]],
		text: `<ul class="a"><li data-k="V">1</li><li>2</li><li class="b">3</li></ul><p>x <b>y</b></p>

<style·>
	ul‿>‿li[‿data-k‿=‿"v"‿i‿] { color: red; }
	li:nth-child(‿2n‿+‿1‿) { margin-top: 1px; }
	li‿+‿li‿,‿p·b { padding-top: 2px; }
	li:not(‿.b‿,‿.c‿) { letter-spacing: 3px; }
	li:is(‿.b‿)‿,‿p‿>‿u { word-spacing: 4px; }
</style‿>
`
	}
};

/** Pairs that both have an error: the code does not depend on the white space.
 *  @type {Record<string, { text: string, what: string }>} */
const ERRORS = {
	duplicate: { text: "<p·title‿=‿'a'·title‿=‿{1}‿>x</p‿>\n", what: 'a duplicate attribute' },
	placement: { text: '<p‿>{@const·x‿=‿1‿}{x}</p‿>\n', what: 'a misplaced const tag' },
	closing: { text: '<p·class‿=‿"a"‿>{#if·1‿}x</p‿>{‿/if‿}\n', what: 'an end tag inside of an unclosed block' }
};

/** White space where an early error forbids it; the first component is accepted. @type {Record<string, { text: string, what: string }>} */
const FORBIDDEN = {
	debug: { text: '<script>\n\tlet x = 1;\n</script>\n{‿@debug x}\n', what: 'before @debug' },
	nested: { text: '{#each [1] as x}<p>{#if x}{x}{‿:else if 2}{/if}</p>{/each}\n', what: 'before :else if in an each block' }
};

/** @param {string} text @param {string} run @param {string} [css] */
const expand = (text, run, css = run) => ({
	first: text.replaceAll('·', ' ').replaceAll('‿', ''),
	second: text.replace(/(<style[^>]*>)([^]*)(?=<\/style)/, (_, tag, sheet) => tag + sheet.replace(/[·‿]/g, css)).replace(/[·‿]/g, run)
});

const pairs = Object.entries(CASES).flatMap(([name, c]) => (c.runs ?? Object.keys(RUNS)).map((r) => ({ ...c, name: `${name}-${r}`, run: RUNS[r], ...expand(c.text, RUNS[r].run, RUNS[r].css) })));
const failing = Object.entries(ERRORS).map(([name, c]) => ({ ...c, name: `error-${name}`, ...expand(c.text, RUNS.lines.run) }));
const forbidden = Object.entries(FORBIDDEN).map(([name, c]) => ({ ...c, name: `forbidden-${name}`, ...expand(c.text, ' ') }));

const outputs = model('white-space-behavior', {
	items: pairs.map((c) => ({ first: astItem(c.first), second: astItem(c.second), setting: { name: 'Main', props: [], others: [], steps: c.steps, scope: 'S', answers: [], literals: [] } }))
});

/** The diagnostics of `check-unified`, with the svelte-ignore comments of `check-ignores` and the codes of
 *  `check-events`, `check-attrs` and `check-structure`, in the order of the model. @param {Array<{ source: string, runes: boolean }>} comps */
const diagnostics = async (comps) =>
	(
		await unifiedComponents(
			comps.map((c) => ({ source: c.source, co: { runes: c.runes }, filename: 'main.svelte' })),
			{ warnings: warningCodes(ROOT), a11y: a11yCodes(path.join(ROOT, 'formal/lean')), ignores: true, events: true, markup: true, closing: true }
		)
	).map((/** @type {any} */ r) => {
		if (!r.syntax && !r.out?.diagnostics) throw new Error(`no diagnostics: ${JSON.stringify(r.out)}`);
		return r.syntax ? [{ code: r.syntax.code, severity: 'error' }] : r.out.diagnostics;
	});
const firsts = await diagnostics([...pairs, ...failing, ...forbidden].map((c) => ({ source: c.first, runes: /** @type {any} */ (c).runes ?? true })));
const seconds = await diagnostics([...pairs, ...failing, ...forbidden].map((c) => ({ source: c.second, runes: /** @type {any} */ (c).runes ?? true })));
const codes = (/** @type {any[]} */ ds) => ds.map((d) => `${d.severity} ${d.code}`).join();
const errorOf = (/** @type {any[]} */ ds) => ds.find((d) => d.severity === 'error')?.code;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @param {string} name @param {Record<string, string>} sources @param {string} description @param {string} fields */
function add(name, sources, description, fields) {
	for (const [f, text] of Object.entries(sources)) files.set(`${name}/${f}`, text);
	files.set(
		`${name}/test.js`,
		`// Generated by tools/lean-packages/00-front-16.js from the Lean models of Annex D
// (formal/lean/SvelteStatic/Pkg00Front16*.lean, Annex D.5). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([SPEC])},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	${fields}
});
`
	);
}

const MAIN = `<script>
	import First from './First.svelte';
	import Second from './Second.svelte';
</script>

<div><First /></div>
<div><Second /></div>
`;

for (const [i, c] of pairs.entries()) {
	const o = outputs[i];
	const fail = (/** @type {string} */ m) => new Error(`${c.name}: ${m}`);
	if (o.error || !o.same) throw fail(`the model says that the components differ: ${JSON.stringify(o).slice(0, 300)}`);
	if (!o.first || JSON.stringify(o.first) !== JSON.stringify(o.second)) throw fail('the outputs differ');
	if (codes(firsts[i]) !== codes(seconds[i])) throw fail(`the diagnostics differ: ${codes(firsts[i])} and ${codes(seconds[i])}`);
	if (errorOf(firsts[i])) throw fail(`the model rejects the component: ${errorOf(firsts[i])}`);
	const steps = o.first.render.steps?.map((/** @type {any} */ s) => s.html);
	if (!steps?.every((/** @type {any} */ h) => typeof h === 'string')) throw fail(JSON.stringify(o.first.render).slice(0, 600));
	o.first.ssr.steps.forEach((/** @type {any} */ s, /** @type {number} */ k) => {
		if (s.html !== steps[k] || s.hydrated?.html !== steps[k]) throw fail(`the outputs of step ${k} are ${JSON.stringify(s).slice(0, 400)}, not ${steps[k]}`);
	});
	const css = o.first.css[0];
	if (css?.errors.length) throw fail(`errors of the style sheet: ${css.errors}`);
	// `render` writes every element with an end tag; the HTML of a void element has none. The declaration of a style
	// attribute is written as the CSSOM serializes it
	const both = (/** @type {string} */ h) => JSON.stringify([h, h].map((x) => `<div>${x.replace(/<\/(br|hr|img|input)>/g, '').replace(/ style="([a-z]+):([a-z]+)"/g, ' style="$1: $2;"')}</div>`).join(' '));
	const warnings = [...firsts[i].map((/** @type {any} */ d) => d.code), ...Array(css?.warnings ?? 0).fill('css_unused_selector')];
	/** @type {string[]} */
	const checks = steps.slice(1).flatMap((/** @type {string} */ h) => ["for (const b of target.querySelectorAll('button')) b.click();", 'flushSync();', `assert.htmlEqual(target.innerHTML, ${both(h)});`]);
	if (css && css.applied.some((/** @type {any} */ a) => a.props.length)) {
		const props = [...new Set(css.applied.flatMap((/** @type {any} */ a) => a.props))].sort();
		const declared = [...new Set([...c.first.matchAll(/\{ ([a-z-]+):/g)].map((m) => m[1]))].sort();
		const expected = css.applied.map((/** @type {any} */ a) => [...a.props].sort().join(' '));
		checks.push(
			'// the properties that the style sheet gives each element, in document order',
			`const props = ${JSON.stringify(props)};`,
			"const plain = window.getComputedStyle(document.body.appendChild(document.createElement('main')));",
			`const given = ${JSON.stringify(expected)};`,
			"const elements = [...target.children].map((root) => [...root.querySelectorAll('*')].map((e) => window.getComputedStyle(e)));",
			'for (const list of elements) {',
			"\tassert.deepEqual(list.map((s) => props.filter((p) => s.getPropertyValue(p) !== plain.getPropertyValue(p)).join(' ')), given);",
			'}',
			'// the model does not decide which elements an An+B expression selects',
			`const [first, second] = elements.map((list) => list.map((s) => ${JSON.stringify(declared)}.map((p) => s.getPropertyValue(p))));`,
			'assert.deepEqual(second, first);'
		);
	}
	const body = checks.join('\n\t\t');
	const args = ['assert', 'target', ...(body.includes('flushSync') ? ['flushSync'] : []), ...(body.includes('window') ? ['window', 'document'] : [])];
	add(
		c.name,
		{ 'main.svelte': MAIN, 'First.svelte': c.first, 'Second.svelte': c.second },
		`${c.what[0].toUpperCase()}${c.what.slice(1)}: a component with ${c.run.what} wherever white space may appear behaves like the one with one space or none`,
		`kind: 'runtime',
	warnings: ${JSON.stringify([...warnings, ...warnings].sort())},${c.runes === undefined ? '' : `\n\tcompileOptions: { runes: ${c.runes} },`}
	html: ${both(steps[0])}${checks.length ? `,\n\ttest({ ${args.join(', ')} }) {\n\t\t${body}\n\t}` : ''}`
	);
}

failing.forEach((c, k) => {
	const [a, b] = [firsts, seconds].map((l) => l[pairs.length + k]);
	const code = errorOf(a);
	if (!code || codes(a) !== codes(b)) throw new Error(`${c.name}: the diagnostics are ${codes(a)} and ${codes(b)}`);
	add(c.name, { 'main.svelte': c.second }, `The error of ${c.what} does not depend on the white space in the tags`, `kind: 'compile-error',\n\tcompileOptions: { runes: true },\n\terror: { code: ${JSON.stringify(code)} }`);
});
forbidden.forEach((c, k) => {
	const [a, b] = [firsts, seconds].map((l) => l[pairs.length + failing.length + k]);
	if (errorOf(a) || errorOf(b) !== 'block_unexpected_character') throw new Error(`${c.name}: the diagnostics are ${codes(a)} and ${codes(b)}`);
	add(c.name, { 'main.svelte': c.second }, `White space after the { is an early error ${c.what}, where the component without it is accepted`, `kind: 'compile-error',\n\tcompileOptions: { runes: true },\n\terror: { code: ${JSON.stringify(errorOf(b))} }`);
});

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
console.log(`${pairs.length + failing.length + forbidden.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
