#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-12) for white space processing (sec-whitespace,
 * CleanFragmentNodes), the work package 02-markup-12, from the Lean model
 * (formal/lean/SvelteRender/Pkg02Markup12*.lean, SvelteSSR/Pkg02Markup12*.lean, Annex D).
 *
 * `svelte-model whitespace` lowers Page.svelte and Child.svelte once and gives the DOM after the mount and after each
 * update, the DOM that the HTML parser gives for the server output, and the DOM after hydration. The abstract syntax is that of the Lean front
 * end. A test mounts Page.svelte in an `output` element of main.svelte, compares the DOM with the model's in each step,
 * and in server mode compares the HTML of the `output` element with the DOM of the first step.
 *
 * Not in the tests, because the reference is known to differ (Annex F): a line feed after a comment at the start of
 * `pre`, a leading line feed in a text that an expression tag follows, and white space as character references.
 *
 *   node tools/lean-packages/02-markup-12.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-12';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const SERVER = 'markup.whitespace.server';
const CHILD = '<i>{@render children?.()}</i>';

/**
 * `source`: Page.svelte without its script. `steps`: its props in each step, as expressions.
 * @typedef {{ name: string, spec: string[], what: string, source: string, steps: Record<string, string>[],
 *   modes?: string[], preserveWhitespace?: boolean }} Case
 */
/** @type {Case[]} */
const CASES = [
	{
		name: 'trim-edges',
		spec: ['markup.whitespace.trim-edges', SERVER],
		what: 'White space at the start and at the end is removed from the root, elements, branches of blocks, snippets and the content of components, also around comments',
		source: `\n\t<u>\n a\t</u>{#if on} \n{v} x \n{:else} \n <b> y</b> {/if}{#each xs as x} {x} , {:else}\t none {/each}{#key v}\n k{v}k\n{/key}{#snippet row(p)} \n r{p} {/snippet}{@render row(v)}<Child> \n c{v}\n </Child><p>\n \t</p><p> <!--n--> \n<!--m--> z <!--o-->\n</p> {v} end \n`,
		steps: [{ on: 'true', v: '1', xs: '[1, 2]' }, { on: 'false', v: '2', xs: '[]' }]
	},
	{
		name: 'collapse-between',
		spec: ['markup.whitespace.collapse-between', SERVER],
		what: 'White space next to an element, a block, a component or a tag is one space, on each side of a text and between two such nodes; U+00A0 stays; an emptied text between comments does not count as white space',
		source: `<p><b>a</b>\n\t  text \t\n<u>b</u> \n {#if on}x{/if}\t<Child>c</Child>\n{@render row()}  {#key v}k{/key} \u00a0 \n<b>d</b>\n\n{v}  <b>e</b> <!--n--> <!--m--> tail</p>{#snippet row()}<s>r</s>\t\t<s>s</s>{/snippet}`,
		steps: [{ on: 'true', v: '1' }, { on: 'false', v: '2' }]
	},
	{
		name: 'trim-blocks',
		spec: ['markup.whitespace.trim-edges', SERVER],
		what: 'White space at the start and at the end is removed from the branches of await blocks, the content of svelte:element and svelte:boundary, a snippet in a component, and an else if branch',
		source: `<p>{#await v} \n none {:then x} \n<b>a</b> {x} \n{/await}</p><svelte:element this={tag}> \n t{v} </svelte:element><svelte:boundary>\n <u> u </u>\n </svelte:boundary><Child>\n {#snippet children()} \n s{v}\t{/snippet} </Child>{#if v === 1} \n one {:else if v === 2} two\n{:else}\t{/if}`,
		steps: [{ v: '1', tag: `'i'` }, { v: '2', tag: `'b'` }, { v: '3', tag: `'b'` }]
	},
	{
		name: 'collapse-comment',
		spec: ['markup.whitespace.collapse-between', SERVER],
		what: 'White space on both sides of a comment next to an element is one space together; so is white space only between an expression tag and an element or block',
		source: `<p><b>a</b> \n<!--n--> x\n<!--m-->\t<u>b</u> y<!--o-->\n\n<i>c</i>{v}\n\n<b>d</b>\n\n{v}\t\n{#if v}e{/if}  {v}</p>`,
		steps: [{ v: '1' }, { v: '2' }]
	},
	{
		name: 'interior',
		spec: ['markup.whitespace.interior', 'markup.whitespace.trim-edges', 'markup.whitespace.collapse-between', SERVER],
		what: 'White space inside a text and next to an expression tag is unchanged, but it is removed at the edge of the fragment and collapsed next to an element',
		source: `<p>a  b\n\tc {v}  \n {w}\t{v} \n d  e  {w}\n</p><div>\n{v} {w}\n\n<b>x  y</b>\n\n{v}  </div>`,
		steps: [{ v: '1', w: `' s '` }, { v: `''`, w: '2' }]
	},
	{
		name: 'removable',
		spec: ['markup.whitespace.removable', SERVER],
		what: 'White space between nodes is removed in select, datalist, table, tbody, thead, tfoot, tr, colgroup and SVG elements, but not in a block in a tr element or in other HTML elements',
		source: `<select> <option>a</option> <option>b</option>\n</select><datalist><option>c</option> \n<option>d</option></datalist><table><colgroup><col> <col></colgroup> <thead><tr><th>h</th>\n<th>i</th></tr> <tr></tr></thead>\n<tbody><tr><td>1</td> <td>2</td>\n{#if on}<td>3</td>\n<td>4</td>{/if}</tr> <tr></tr></tbody> <tfoot><tr></tr> <tr></tr></tfoot></table><ul><li>x</li> <li>y</li></ul><svg><g></g> <g><rect></rect>\n<rect></rect></g>\n{#if on}<g></g> <g></g>{/if}</svg>`,
		steps: [{ on: 'true' }, { on: 'false' }]
	},
	{
		name: 'removable-expressions',
		spec: ['markup.whitespace.removable', 'markup.whitespace.interior', SERVER],
		what: 'In SVG, a single space between two expression tags is removed and other white space there is kept; next to one expression tag only it is removed; the white space of other texts is collapsed',
		source: `<svg><g>{v} {w}</g><g>{v}  {w}</g><g>{v}\n{w}</g><g>{v} \n<rect></rect> {w}</g><g><rect></rect>\n t \n<rect></rect></g></svg><p>{v} {w}</p>`,
		steps: [{ v: '1', w: '2' }, { v: '3', w: `''` }]
	},
	{
		name: 'svg-text',
		spec: ['markup.whitespace.svg-text', SERVER],
		what: 'In a text element, and in the elements and blocks in it at any depth, white space between nodes is one space, and unchanged between two expression tags',
		source: `<svg><text><tspan>a</tspan>\n\t<tspan>b</tspan> {v} {w}  {v}\n<a><tspan>c</tspan>\n<tspan>d</tspan></a>{#if on}<tspan>e</tspan>  <tspan>f</tspan>{/if}</text> <g><rect></rect> <rect></rect></g></svg>`,
		steps: [{ on: 'true', v: '1', w: '2' }, { on: 'false', v: '3', w: '4' }]
	},
	{
		name: 'pre',
		spec: ['markup.whitespace.pre', SERVER],
		what: 'White space in a pre element is unchanged at any depth: in elements, blocks and components in it, and in a textarea element; not after it',
		source: `<pre> a  \t<b> \n b </b> \n<b>\n</b>{#if on}\n  {v} \n{:else} \n{/if} {#each xs as x} {x}\n {/each}<Child> \n c {v} </Child>\n</pre> \n <p> d </p><textarea> t \n\n u </textarea>`,
		steps: [{ on: 'true', v: '1', xs: '[1, 2]' }, { on: 'false', v: '2', xs: '[2]' }]
	},
	{
		name: 'pre-blocks',
		spec: ['markup.whitespace.pre', SERVER],
		what: 'White space in a pre element is unchanged in a snippet, a key block, an await block and a component with only white space in it',
		source: `<div><pre>a{#snippet row(p)} \n {p}  {/snippet}{@render row(v)}{#key v}\n k \n{/key}{#await v}{:then x}  {x}\n{/await}<Child> \n </Child><select> <option>o</option>\n<option>p</option></select></pre></div>`,
		steps: [{ v: '1' }, { v: '2' }]
	},
	{
		name: 'pre-newline',
		spec: ['markup.whitespace.pre-newline', 'markup.whitespace.pre', SERVER],
		what: 'One line feed, with a carriage return before it or not, is removed at the start of pre and textarea, and no other; an element in pre keeps it',
		source: `<pre>\nx\n</pre><pre>\r\ny</pre><pre>\n\n z</pre><pre>\n</pre><pre>\n<b>\nq</b></pre><pre> \nw</pre><textarea>\nt</textarea><textarea>\n\nu</textarea>`,
		steps: [{}]
	},
	{
		name: 'pre-newline-value',
		spec: ['markup.whitespace.pre-newline-value'],
		what: 'A line feed at the start of the value of an expression tag at the start of a pre element is content, after the mount, after hydration and after updates (whether the server output keeps it for the HTML parser is implementation-defined)',
		source: `<pre>{v}</pre><pre>{v} a <b>b</b></pre><pre>{#if v}{v}{/if}</pre>`,
		steps: [{ v: `'\\nx'` }, { v: `'\\n\\ny'` }, { v: `'z'` }, { v: `'\\n'` }],
		modes: ['client', 'hydrate']
	},
	{
		name: 'preserve-option',
		spec: ['markup.whitespace.preserve-option', SERVER],
		what: 'With preserveWhitespace: true the white space of every fragment is unchanged: the root, elements, blocks, snippets, components, select, SVG; only the line feed at the start of pre is removed',
		source: ` \n<p> a \n<b> b </b>\n\n<b>c</b> {v} {v}\n</p>\n{#if on} \n <b>d</b>  {:else} e {/if} {#each xs as x}\n{x} {/each}{#snippet row()} \n<s>r</s> {/snippet}{@render row()}<Child> \n </Child><Child> f </Child><select> <option>g</option>\n<option>h</option> </select><svg> <g></g>\n<g></g> </svg><pre>\n i </pre>\n`,
		steps: [{ on: 'true', v: '1', xs: '[1, 2]' }, { on: 'false', v: '2', xs: '[]' }],
		preserveWhitespace: true
	}
];

/** @type {string[]} */
const unexpected = [];
const lit = (/** @type {any} */ v) => JSON.stringify(v).replaceAll('\u00a0', '\\u00a0');

/** The parameters of a snippet block without their parentheses, as the render commands read them. @param {any} value @returns {any} */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const params = out.snippetBlock?.b.parameters;
	if (params) params.text = params.text.replace(/^\((.*)\)$/s, '$1');
	return out;
}

const [childAst, ...asts] = await runAst([CHILD, ...CASES.map((c) => c.source)].map((s) => astItem(s)));
if (!childAst.component) throw new Error(lit(childAst));
const inputs = CASES.map((c, k) => {
	if (!asts[k].component) unexpected.push(`${c.name}: ${lit(asts[k]).slice(0, 300)}`);
	return {
		main: 'Main',
		compileOptions: { preserveWhitespace: c.preserveWhitespace ?? false },
		components: [
			{ name: 'Main', props: Object.keys(c.steps[0]).map((name) => ({ name, default: null })), fragment: forRender(asts[k].component?.fragment ?? []) },
			{ name: 'Child', props: [{ name: 'children', default: null }], fragment: forRender(childAst.component.fragment) }
		],
		steps: c.steps.map((s) => Object.entries(s))
	};
});
/** @type {any[]} */
const results = JSON.parse(execFileSync(BIN, ['whitespace'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** @type {Map<string, string>} */
const files = new Map();
for (const [k, c] of CASES.entries()) {
	const res = results[k];
	const modes = c.modes ?? ['client', 'hydrate', 'server'];
	if (res.error || res.steps.length !== c.steps.length || res.steps.some((/** @type {any} */ s) => typeof s.html !== 'string' || typeof s.body !== 'string')) {
		unexpected.push(`${c.name}: ${lit(res).slice(0, 600)}`);
		continue;
	}
	// SvelteSSR.Pkg02Markup12.server and hydrates: one DOM on the client, in the parsed server output and after hydration
	const [first] = res.steps;
	if (first.parsed !== first.html || res.hydrated.html !== first.html || !res.hydrated.adopted) unexpected.push(`${c.name}: the client and the server differ: ${lit(res).slice(0, 900)}`);
	const names = Object.keys(c.steps[0]);
	const usesChild = c.source.includes('<Child');
	const script = [usesChild ? `import Child from './Child.svelte';` : '', names.length ? `let { ${names.join(', ')} } = $props();` : ''].filter(Boolean);
	// no white space between the script and the template: the root fragment is the source of the model
	files.set(`${c.name}/Page.svelte`, `${script.length ? `<script>\n${script.map((l) => `\t${l}\n`).join('')}</script>` : ''}${c.source}`);
	if (usesChild) files.set(`${c.name}/Child.svelte`, `<script>\n\tlet { children } = $props();\n</script>${CHILD}`);
	files.set(
		`${c.name}/main.svelte`,
		`<script>
	import Page from './Page.svelte';
	const steps = [
${c.steps.map((s) => `\t\t{ ${Object.entries(s).map(([n, v]) => `${n}: ${v}`).join(', ')} }`).join(',\n')}
	];
	let i = $state(0);
</script>
<output><Page${names.map((n) => ` ${n}={steps[i].${n}}`).join('')} /></output><button onclick={() => i++}>next</button>
`
	);
	const parts = [];
	if (modes.includes('client'))
		parts.push(`	test({ target, assert, flushSync }) {
		const output = target.querySelector('output');
		for (const [i, html] of steps.entries()) {
			if (i > 0) {
				target.querySelector('button').click();
				flushSync();
			}
			assert.equal(canon(output.childNodes), html, 'step ' + i);
		}
	}`);
	if (modes.includes('server'))
		parts.push(`	testServer({ html, assert }) {
		// without the hydration markers, and read as the HTML parser does: it drops a line feed after the start tags of
		// pre and textarea; the start tag of a void element ends in "/>" or ">"
		const body = html.replace(/<!--[^]*?-->/g, '').replaceAll('/>', '>').replace(/(<(?:pre|textarea)>)\\n/g, '$1');
		assert.equal(body.slice(body.indexOf('<output>') + 8, body.indexOf('</output>')), steps[0].replaceAll('svg:', '').replaceAll('</col>', ''));
	}`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/02-markup-12.js from the Lean model
// (formal/lean/SvelteRender/Pkg02Markup12*.lean, SvelteSSR/Pkg02Markup12*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The DOM after the mount and after each update (\`svelte-model whitespace\`). */
const steps = [
${res.steps.map((/** @type {any} */ s) => `\t${lit(s.html)}`).join(',\n')}
];

/** The DOM as the model writes it: adjacent texts joined, comments left out, SVG tags prefixed. */
function canon(nodes) {
	let out = '';
	for (const n of nodes) {
		if (n.nodeType === 3) out += n.data.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
		else if (n.nodeType === 1) {
			const tag = (n.namespaceURI === 'http://www.w3.org/2000/svg' ? 'svg:' : '') + n.localName;
			out += \`<\${tag}>\${canon(n.childNodes)}</\${tag}>\`;
		}
	}
	return out;
}

export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${lit(modes)},
${c.preserveWhitespace ? '	compileOptions: { preserveWhitespace: true },\n' : ''}${parts.join(',\n')}
});
`
	);
}
if (unexpected.length) {
	console.error(unexpected.join('\n'));
	process.exit(1);
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written`);
}
