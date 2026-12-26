#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-08) for the DOM nodes of texts, comments,
 * expression tags and regular elements (sec-instantiatefragment, sec-text, sec-comments,
 * sec-expression-tag-runtime, sec-elements-runtime, sec-template-element), the work package 02-markup-08,
 * from the Lean model (formal/lean/SvelteRender/Pkg02Markup08*.lean, SvelteSSR/Pkg02Markup08*.lean, Annex D):
 *
 * - `svelte-model render-markup` gives the DOM of every step node by node, with the identity of each node and
 *   the `Text` nodes whose data the update writes;
 * - `svelte-model ssr-markup` gives the HTML of the server without hydration markers;
 * - `svelte-model text-effects` gives the text runs that each flush evaluates, and their Strings.
 *
 * The abstract syntax of Page.svelte is that of the Lean front end. A test mounts Page.svelte in an `output`
 * element of main.svelte, compares the nodes one by one (not the HTML), goes to the next step with a button,
 * and checks that a node with an identity that the model keeps is the same node, that a node that the model
 * destroys is not in the document, and that the data of exactly the nodes that the model writes was set
 * (`MutationObserver`). Empty `Text` nodes and comments without a letter are left out on both sides: the
 * implementation may use such nodes as anchors and hydration markers.
 *
 * On the client the position of the nodes that follow a `command` element is implementation-defined, so that
 * test compares the nodes in tree order without their parents.
 *
 *   node tools/lean-packages/02-markup-08.js [--check]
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
const KEY = '90-formal-pkg-02-markup-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

/**
 * `steps`: the props of Page.svelte in each step, as expressions. `server`: strings that the server output
 * must not contain; its presence asks for the comparison of the server output.
 * @typedef {{ name: string, spec: string[], what: string, source: string, steps: Record<string, string>[],
 *   modes?: string[], preserveComments?: boolean, flat?: boolean, server?: string[] }} Case
 */
/** @type {Case[]} */
const CASES = [
	{
		name: 'fragment-order',
		spec: ['markup.fragment.order', 'text.runtime.node'],
		what: 'The nodes of texts, runs, elements, blocks, snippets and components are in source order, and a text without neighbours is one Text node',
		source: `start {a}<b>one</b> two {#if on}<i>if</i>{a}{:else}else{/if} three{#each xs as x (x)}<u>{x}</u>{:else}none{/each}{#key a}<s>key</s>{/key}{#snippet row(v)}<q>{v}</q>row{/snippet}<p>x<em>y</em>z{@render row(a)}w</p>{@render row('r')}end`,
		steps: [{ a: '1', on: 'true', xs: `['p', 'q']` }, { a: '2', on: 'false', xs: `['q', 'r', 'p']` }, { a: '2', on: 'true', xs: '[]' }]
	},
	{
		name: 'text-run-strings',
		spec: ['markup.expression-tag.stringify', 'markup.expression-tag.nullish', 'markup.expression-tag.no-html', 'markup.expression-tag.update'],
		what: 'A run is the texts and the converted values joined, undefined and null are empty, markup is not parsed, and the same Text node gets the new String only if it differs',
		source: `<p>a{v}b{w} &lt;c&gt;</p><p>[{v}]</p><p>{w ?? 'none'}{v}</p><p>{v}{w}</p>`,
		steps: [
			{ v: '1', w: `'<b>x</b>'` },
			{ v: `'1'`, w: `'<b>x</b>'` },
			{ v: 'null', w: 'undefined' },
			{ v: 'undefined', w: 'null' },
			{ v: '[1, null, [2, 3]]', w: '0' },
			{ v: '{ k: 1 }', w: 'false' },
			{ v: `'<!--n-->&amp;'`, w: `''` }
		],
		server: ['<b>', '<!--n-->']
	},
	{
		name: 'comment-removed',
		spec: ['markup.comment.removed'],
		what: 'Without preserveComments no comment is in the DOM or in the server output, and the texts around a comment are neighbours',
		source: `<!--first note--><p>a<!--note-->b <!--note--> {x}<!--note-->c</p>{#if x}<!--note-->{x}<!--note-->{/if}<!--note--><div><!--note--></div>`,
		steps: [{ x: '1' }, { x: '2' }],
		server: ['note']
	},
	{
		name: 'comment-preserved',
		spec: ['markup.comment.preserved', 'markup.fragment.order'],
		what: 'With preserveComments each comment is a Comment node with its data at its position',
		source: `<!--first--><p>a<!-- second & <b> -->{x}<!--third--></p>{#if x}<!--fourth-->{x}{/if}<div><!--fifth--><i>i</i></div>`,
		steps: [{ x: '1' }, { x: '0' }, { x: '2' }],
		modes: ['client'],
		preserveComments: true
	},
	{
		name: 'throws-create',
		spec: ['markup.expression-tag.throws'],
		what: 'An exception of an expression tag in the content of a new branch propagates from the update',
		source: `{#if on}<p>a <b>{o.p.q}</b></p>{:else}off{/if}`,
		steps: [{ on: 'false', o: '{ p: null }' }, { on: 'true', o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-update',
		spec: ['markup.expression-tag.throws'],
		what: 'An exception of an expression tag that is evaluated again propagates from the update',
		source: `<p>a {o.p.q}</p>`,
		steps: [{ o: '{ p: { q: 1 } }' }, { o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-fallback',
		spec: ['markup.expression-tag.throws'],
		what: 'An exception of an expression tag in the else fragment of an each block that becomes empty propagates from the update',
		source: `{#each xs as x}<i>{x}</i>{:else}<p>{o.p.q}</p>{/each}`,
		steps: [{ xs: '[1, 2]', o: '{ p: null }' }, { xs: '[]', o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-dynamic',
		spec: ['markup.expression-tag.throws'],
		what: 'An exception of an expression tag in the content of a new svelte:element propagates from the update',
		source: `<svelte:element this={t}><b>{o.p.q}</b></svelte:element>`,
		isolate: 'svelte 5.59.2 keeps the effect of the element as the owner of the animations of later tests',
		steps: [{ t: 'null', o: '{ p: null }' }, { t: `'h1'`, o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-failed',
		spec: ['markup.expression-tag.throws'],
		what: 'An exception of an expression tag in the failed snippet of a boundary propagates from the update',
		source: `<svelte:boundary><p>a {o.p.q}</p>{#snippet failed(e)}<b>{r.p.q}</b>{/snippet}</svelte:boundary>`,
		steps: [{ o: '{ p: { q: 1 } }', r: '{ p: null }' }, { o: '{ p: null }', r: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-boundary-create',
		spec: ['markup.expression-tag.throws'],
		what: 'A boundary catches the exception of an expression tag at instantiation, and the nodes around it are there',
		source: `<i>x</i><svelte:boundary><p>a {o.p.q}</p>{#snippet failed(e)}<b>failed</b>{/snippet}</svelte:boundary><u>y</u>`,
		steps: [{ o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'throws-boundary-update',
		spec: ['markup.expression-tag.throws', 'markup.element.destroy'],
		what: 'A boundary catches the exception of an expression tag in an update, and its content is destroyed',
		source: `<i>x</i><svelte:boundary><p>a {o.p.q}</p>{#snippet failed(e)}<b>failed</b>{/snippet}</svelte:boundary><u>y</u>`,
		steps: [{ o: '{ p: { q: 1 } }' }, { o: '{ p: { q: 2 } }' }, { o: '{ p: null }' }],
		modes: ['client']
	},
	{
		name: 'command-client',
		spec: ['markup.void.command'],
		what: 'The nodes that follow a command element are rendered in order (compared in tree order)',
		source: `<div><b>a</b><command title="t"><i>c</i>d<u>e</u></div>`,
		steps: [{}],
		modes: ['client'],
		flat: true
	},
	{
		name: 'command-server',
		spec: ['markup.void.command'],
		what: 'The server output has no end tag for a command element, and what follows it is in order',
		source: `<div><b>a</b><command title="t"><i>{x}</i>d{x}<command><u>e</u></div>`,
		steps: [{ x: '1' }],
		modes: ['server'],
		server: ['</command>']
	},
	{
		name: 'element-create',
		spec: ['markup.element.create', 'markup.element.lowercase'],
		what: 'An element has its tag name (ASCII lowercase in the HTML namespace, kept in SVG), its namespace and the nodes of its content',
		source: `<dIV title="t"><sPAN>a{x}</sPAN></dIV><svg><clipPath><rect></rect></clipPath><linearGradient></linearGradient><g><foreignObject><sTRONG>{x}</sTRONG></foreignObject></g></svg><math><mi>{x}</mi><mrow><mn>1</mn></mrow></math>`,
		steps: [{ x: '1' }, { x: '2' }]
	},
	{
		name: 'element-noscript',
		spec: ['markup.element.noscript', 'markup.fragment.order'],
		what: 'On the client a noscript element is empty and has no attributes',
		source: `<p>a</p><noscript title="t" lang={x} is="x-n" class:c={x} style:color={x} onclick={x}><b>b</b>{x}</noscript><p>{x}</p><nOSCRIPT title="t">c</nOSCRIPT>`,
		steps: [{ x: `'1'` }, { x: `'2'` }],
		modes: ['client']
	},
	{
		name: 'element-is',
		spec: ['markup.element.is-static'],
		what: 'A text-only is attribute makes a customized built-in element, also with a spread attribute',
		source: `<p is="m08-a">a</p><p {...{ title: x }} is="m08-b">b</p>{#if x}<b is={'m08-c'} title="t">c</b><i is="m08-d">d</i>{/if}<p>e</p>`,
		steps: [{ x: `'1'` }, { x: `''` }, { x: `'2'` }]
	},
	{
		name: 'element-script',
		spec: ['markup.element.script'],
		what: 'A nested script element has its raw text as content',
		source: `<div><script type="a"> if (a < b && "{x}") { '<b>' } &amp;\n </script>{#if x}<script type="a">{x}</script>{/if}<script type="a"></script></div>`,
		steps: [{ x: '1' }, { x: '0' }]
	},
	{
		name: 'element-upper-case',
		spec: ['markup.element.lowercase', 'markup.element.create', 'html.template.content'],
		what: 'An element named sCRIPT or tEMPLATE is a script or template element whose content is a fragment with expression tags',
		source: `<div><sCRIPT type="a">{x}</sCRIPT><tEMPLATE><b>{x}</b></tEMPLATE></div>`,
		steps: [{ x: '1' }, { x: '2' }]
	},
	{
		name: 'template-content',
		spec: ['html.template.content'],
		what: 'The content of a template element is in its template contents',
		source: `<template><p>a{x}</p>b<i>c</i></template><div><template></template><template title="t">{#if x}<b>{x}</b>{/if}<template>d</template></template></div>`,
		steps: [{ x: '1' }, { x: '2' }, { x: '0' }]
	},
	{
		name: 'element-destroy',
		spec: ['markup.element.destroy'],
		what: 'The elements of a destroyed branch, item, key block, fallback and dynamic element leave the document, and the others stay',
		source: `<div>{#if k > 1}<p><b>if</b></p>{:else}<i>else</i>{/if}{#each xs as x (x)}<u>{x}</u>{:else}<q>none</q>{/each}{#key k}<s>key</s>{/key}<svelte:element this={t}><em>{k}</em></svelte:element></div><p>stays</p>`,
		steps: [
			{ k: '1', xs: `['a', 'b', 'c']`, t: `'h1'` },
			{ k: '2', xs: `['c', 'a']`, t: `'h1'` },
			{ k: '2', xs: '[]', t: `'h2'` },
			{ k: '0', xs: `['a']`, t: 'null' }
		]
	}
];

// ---- the reactive test ---------------------------------------------------------------------------
const EFFECTS = {
	name: 'text-run-effects',
	spec: ['markup.expression-tag.update', 'markup.expression-tag.static'],
	what: 'A run is evaluated again when a value that it read changes, a run without a reactive value once, and the Text nodes stay',
	sources: { a: '1', b: '2' },
	/** The expression of each run, the state that it reads, and the texts around it. */
	runs: [
		{ expr: 'a', reads: ['a'] },
		{ expr: 'b', reads: ['b'] },
		{ expr: 'a + b', reads: ['a', 'b'] },
		{ expr: `a > 1 ? 'x' : 'y'`, reads: ['a'] },
		{ expr: `'k' + 1`, reads: [] }
	],
	ops: [{ a: '2' }, { a: '2' }, { b: '3' }, { a: '5', b: '0' }, {}]
};

// ---- the model -----------------------------------------------------------------------------------
/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));
/** @type {string[]} */
const unexpected = [];
/** The parameters of the snippets without their parentheses, as the lowering reads them. @param {any} value @returns {any} */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const params = out.snippetBlock?.b.parameters;
	if (params) params.text = params.text.replace(/^\((.*)\)$/s, '$1');
	return out;
}
const asts = await runAst(CASES.map((c) => astItem(c.source)));
const inputs = CASES.map((c, k) => {
	if (!asts[k].component) unexpected.push(`${c.name}: ${JSON.stringify(asts[k]).slice(0, 300)}`);
	return {
		main: 'Main',
		preserveComments: c.preserveComments ?? false,
		components: [{ name: 'Main', props: Object.keys(c.steps[0]).map((name) => ({ name, default: null })), fragment: forRender(asts[k].component?.fragment ?? []) }],
		steps: c.steps.map((s) => Object.entries(s))
	};
});
const client = model('render-markup', inputs);
const server = model('ssr-markup', inputs.map((input) => (input.preserveComments ? { ...input, steps: [], components: [{ ...input.components[0], fragment: [] }] } : input)));

/** Without empty texts, with the identity of each node. @param {any[]} nodes @param {string[]} ids @returns {any[]} */
const withIds = (nodes, ids) =>
	nodes.flatMap((n) => {
		const id = ids.shift();
		if (n.text !== undefined) return n.text === '' ? [] : [{ id, text: n.text }];
		if (n.comment !== undefined) return [{ id, comment: n.comment }];
		if (n.raw !== undefined) throw new Error('an HTML tag');
		const { name, ns, is, attrs } = n;
		const children = withIds(n.children, ids);
		const contents = withIds(n.contents, ids);
		return [{ id, name: ns + name, ...(is === null ? {} : { is }), attrs: Object.fromEntries(attrs), children, ...(contents.length ? { contents } : {}) }];
	});
/** @param {any[]} nodes @returns {any[]} */
const flatten = (nodes) => nodes.flatMap((n) => (n.name === undefined ? [n] : [{ ...n, children: [] }, ...flatten(n.children)]));

// ---- the files -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const HEAD = `// Generated by tools/lean-packages/02-markup-08.js from the Lean model
// (formal/lean/SvelteRender/Pkg02Markup08*.lean, SvelteSSR/Pkg02Markup08*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
/** @param {any} v */
const lit = (v) => JSON.stringify(v);
/** @param {any[]} steps */
const lines = (steps) => `[\n${steps.map((s) => `\t${lit(s)}`).join(',\n')}\n]`;

const READ = `/** The nodes, without empty texts and comments without a letter (anchors, hydration markers). */
const ns = { 'http://www.w3.org/2000/svg': 'svg:', 'http://www.w3.org/1998/Math/MathML': 'math:' };
function read(nodes, seen) {
	return [...nodes].flatMap((n) => {
		if (n.nodeType === 3 && n.data === '') return [];
		if (n.nodeType === 8 && !/[a-z]/.test(n.data)) return [];
		seen.push(n);
		if (n.nodeType === 3) return [{ text: n.data }];
		if (n.nodeType === 8) return [{ comment: n.data }];
		const attrs = Object.fromEntries([...n.attributes].map((a) => [a.name, a.value]).sort(([a], [b]) => (a < b ? -1 : 1)));
		const children = read(n.childNodes, seen);
		const contents = n.content ? read(n.content.childNodes, seen) : [];
		return [{ name: (ns[n.namespaceURI] ?? '') + n.localName, attrs, children, ...(contents.length ? { contents } : {}) }];
	});
}
`;
/** The expected nodes without what the test checks apart. @type {string} */
const SPLIT = `/** The identities of expected nodes in tree order, and the nodes without them. */
function split(nodes, ids, is) {
	return nodes.map(({ id, is: value, ...n }) => {
		ids.push(id);
		is.push(value);
		if (n.children) n.children = split(n.children, ids, is);
		if (n.contents) n.contents = split(n.contents, ids, is);
		return n;
	});
}
`;

for (const [k, c] of CASES.entries()) {
	const out = client[k];
	if (out.error || server[k].error) {
		unexpected.push(`${c.name}: ${lit(out.error ?? server[k].error)}`);
		continue;
	}
	const modes = c.modes ?? ['client', 'hydrate', ...(c.server ? ['server'] : [])];
	const names = Object.keys(c.steps[0]);
	const steps = out.steps.map((/** @type {any} */ s) => {
		if (s.error) return { error: s.error.js?.split(':')[0] ?? unexpected.push(`${c.name}: ${lit(s.error)}`) };
		const dom = withIds(s.dom, [...s.ids]);
		return { dom: c.flat ? flatten(dom) : dom, writes: s.writes.map((/** @type {string[]} */ w) => w[1]) };
	});
	if (c.name.startsWith('throws-') && !c.name.includes('boundary') !== Boolean(steps.at(-1).error)) unexpected.push(`${c.name}: ${lit(steps)}`);
	const isNames = [...new Set(lit(steps).match(/"is":"[^"]*","attrs"/g) ?? [])].length;
	files.set(`${c.name}/Page.svelte`, `${names.length ? `<script>\n\tlet { ${names.join(', ')} } = $props();\n</script>\n\n` : ''}${c.source}\n`);
	files.set(
		`${c.name}/main.svelte`,
		`<script>
	import Page from './Page.svelte';
	const steps = [
${c.steps.map((s) => `\t\t{ ${Object.entries(s).map(([n, v]) => `${n}: ${v}`).join(', ')} }`).join(',\n')}
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
`
	);
	const client1 = modes.includes('client');
	const html = server[k].steps[0]?.body;
	const testServer = c.server
		? `	testServer({ html, assert }) {
		for (const text of ${lit(c.server)}) assert.ok(!html.includes(text), text);
		// without the comments of the implementation; the start tag of a void element ends in "/>" or ">"
		const body = html.replace(/<!--[^a-z]*?-->/g, '').replaceAll('/>', '>');
		assert.equal(body.slice(body.indexOf('<output>') + 8, body.indexOf('</output>')), ${lit(html)});
	}`
		: '';
	const body = `	test({ target, assert, flushSync, window }) {
		const output = target.querySelector('output');
		const button = target.querySelector('button');
${isNames ? `		const classes = {};\n` : ''}		const nodes = new Map();
		let before = [];
		const observer = new window.MutationObserver(() => {});
		/** Every Text node of the output and of the template contents in it. */
		const texts = (node) => (node.nodeType === 3 ? [node] : [...node.childNodes, ...(node.content?.childNodes ?? [])].flatMap(texts));
		const observe = (node) => {
			observer.observe(node, { characterData: true, subtree: true });
			for (const t of node.querySelectorAll('template')) observe(t.content);
		};
		let known = [];
		for (const [i, step] of steps.entries()) {
			if (step.error) {
				assert.throws(() => {
					button.click();
					flushSync();
				}, (e) => String(e.name ?? e) === step.error, 'step ' + i);
				break;
			}
			if (i > 0) {
				button.click();
				flushSync();
			}
			// the texts that were there before and whose data was set
			const written = observer.takeRecords().filter((r) => known.includes(r.target)).map((r) => r.target.data);
			assert.deepEqual(i > 0 ? written.sort() : [], [...step.writes].sort(), 'writes of step ' + i);
			const seen = [];
			const ids = [];
			const is = [];
			const expected = split(step.dom, ids, is);
			const actual = read(output.childNodes, seen);
			assert.deepEqual(${c.flat ? `actual.flatMap(function flat(n) {
				return n.children ? [{ ...n, children: [] }, ...n.children.flatMap(flat)] : [n];
			})` : 'actual'}, expected, 'step ' + i);
			for (const [j, id] of ids.entries()) {
				if (nodes.has(id)) assert.equal(seen[j], nodes.get(id), 'node ' + id + ' stays in step ' + i);
				else assert.ok(!before.includes(seen[j]), 'node ' + id + ' is new in step ' + i);
				nodes.set(id, seen[j]);
			}
			for (const node of before) if (!seen.includes(node) && node.nodeType === 1) assert.ok(!node.isConnected, 'removed in step ' + i);
			before = seen;
			known = texts(output);
			observe(output);
${
	isNames
		? `			for (const [j, node] of seen.entries()) {
				if (is[j] === undefined) continue;
				classes[is[j]] ??= window.customElements.get(is[j]);
				if (!classes[is[j]]) {
					classes[is[j]] = class extends node.constructor {};
					window.customElements.define(is[j], classes[is[j]], { extends: node.localName });
				}
				assert.ok(node instanceof classes[is[j]], is[j] + ' in step ' + i);
			}
`
		: ''
}		}
	}`;
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
${client1 ? `/** The DOM of each step (\`svelte-model render-markup\`): \`id\` is the identity of a node, \`writes\` the texts whose data is set. */\nconst steps = ${lines(steps)};\n\n${READ}\n${SPLIT}\n` : ''}export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: ${client1 ? `'runtime'` : `'ssr'`},
${client1 ? `	modes: ${lit(modes)},\n` : ''}${c.isolate ? `	isolate: true, // ${c.isolate} (sec-annex-f-animate-after-element-throw)\n` : ''}${c.preserveComments ? `	compileOptions: { preserveComments: true },\n` : ''}${[client1 ? body : '', testServer].filter(Boolean).join(',\n')}
});
`
	);
}
{
	const c = EFFECTS;
	const [out] = model('text-effects', [{
		sources: Object.entries(c.sources),
		runs: c.runs.map((r) => [{ text: '[' }, r, { text: ']' }]),
		ops: c.ops.map((o) => Object.entries(o))
	}]);
	if (out.error) unexpected.push(`${c.name}: ${lit(out.error)}`);
	files.set(
		`${c.name}/main.svelte`,
		`<script>
${Object.entries(c.sources).map(([n, v]) => `\tlet ${n} = $state(${v});`).join('\n')}
	const ops = [
${c.ops.map((o) => `\t\t() => { ${Object.entries(o).map(([n, v]) => `${n} = ${v};`).join(' ')} }`).join(',\n')}
	];
	const see = (run, value) => {
		console.log(run);
		return value;
	};
</script>

${c.runs.map((r, i) => `<p>[{see(${i}, ${r.expr})}]</p>`).join('\n')}
{#each ops as op}
	<button onclick={op}>write</button>
{/each}
`
	);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}
/** After the mount and after each write: the runs that are evaluated, and the String of each run (\`svelte-model text-effects\`). */
const steps = ${lines(out.steps ?? [])};

export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const texts = () => [...target.querySelectorAll('p')].map((p) => [...p.childNodes].find((n) => n.nodeType === 3 && n.data !== ''));
		const nodes = texts();
		const buttons = target.querySelectorAll('button');
		for (const [i, step] of steps.entries()) {
			if (i > 0) {
				buttons[i - 1].click();
				flushSync();
			}
			// one evaluation is seen once in each mode; their order is that of the effects
			assert.deepEqual(logs.splice(0).sort(), [...step.evaluated].sort(), 'step ' + i);
			assert.deepEqual(nodes.map((n) => n.data), step.texts, 'step ' + i);
			assert.deepEqual(texts(), nodes, 'the Text nodes stay in step ' + i);
		}
	}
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
	console.log(`${KEY}: ${CASES.length + 1} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length + 1} tests written`);
}
