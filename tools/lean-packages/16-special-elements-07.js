#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-07) for the server output of
 * title elements, svelte:window, svelte:document and svelte:body, and for the hydration of the content of
 * svelte:head, from the Lean model of the package 16-special-elements-07 (Annex D.7). The command `head-hydrate`
 * (SvelteSSR/Pkg16SpecialElements07Command.lean) renders a component, hydrates it over the output, updates and
 * unmounts it, and gives the expressions that the server evaluated, the document after each step and the
 * server-rendered elements that are still in it.
 *
 * - title-*: the title elements of a render: order, blocks, components, values, escaping, none;
 * - window, document, body: the server evaluates and outputs nothing for these elements;
 * - no-output: these elements add no node when hydrated or mounted;
 * - hydrate-*: elements, blocks, {@html} tags, components, several instances of a component in head content;
 * - missing-*: no head content in the document, or not that of all instances.
 *
 * The inputs avoid what the reference is known to do wrong: a component with a svelte:head inside the content of
 * svelte:head, when that component or the content has other nodes (sec-annex-f-head-nested-hydrate), and items of an each block that
 * render nothing but head content (sec-annex-f-head-each).
 *
 *   node tools/lean-packages/16-special-elements-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-16-special-elements-07');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/** @param {any} input */
function model(input) {
	const out = JSON.parse(execFileSync(BIN, ['head-hydrate'], { input: JSON.stringify(input), encoding: 'utf8' }));
	if (typeof out.error === 'string') throw new Error(out.error);
	return out;
}

/* ---------- templates ---------- */

/** An expression: a name in the values. @param {string} e */
const v = (e) => ({ e });
/** @param {any} x */
const part = (x) => (typeof x === 'string' ? { s: x } : x);
/** @param {any[]} ps */
const text = (...ps) => ({ text: ps.map(part) });
/** @param {any[]} ps */
const title = (...ps) => ({ title: ps.map(part) });
/** @param {string} tag @param {Record<string, any>} [attrs] @param {any[]} [kids] */
const el = (tag, attrs = {}, kids = []) => ({ el: tag, attrs: Object.entries(attrs).map(([k, x]) => [k, part(x)]), kids });
/** @param {string} name @param {any} content */
const meta = (name, content) => el('meta', { name, content });
/** @param {string} e */
const html = (e) => ({ html: e });
/** @param {string} e @param {any[]} yes @param {any[]} [no] */
const iff = (e, yes, no = []) => ({ block: e, kind: 'if', bodies: [[1, yes], [0, no]] });
/** The items are numbers from 1 to 4; an item writes its number with `item`. @param {string} e @param {(k: any) => any[]} f */
const each = (e, f) => ({ block: e, kind: 'each', bodies: [1, 2, 3, 4].map((k) => [k, f(String(k))]), source: f(ITEM) });
/** @param {string} e @param {any[]} kids */
const key = (e, kids) => ({ block: e, kind: 'key', bodies: [1, 2, 3].map((k) => [k, kids]) });
/** A svelte:element: its title elements are title elements, so its content is a fragment in a block that is always there, with an
 *  expression without a name. @param {string} tag @param {Record<string, any>} attrs @param {any[]} kids */
const dyn = (tag, attrs, kids) => ({ ...el(tag, attrs, [{ block: '', kind: 'content', bodies: [[1, kids]] }]), dyn: true });
/** @param {any[]} body */
const head = (...body) => ({ head: body });
/** @param {string} name @param {any[]} body */
const comp = (name, ...body) => ({ comp: name, body });
/** @param {string} g @param {Record<string, string>} its attribute or directive -> expression */
const glob = (g, its) => ({ glob: g, its: Object.entries(its) });
/** The number of an item in the source of an each block. */
const ITEM = { item: true };

/* ---------- source text ---------- */

/** @param {any} p */
const partSrc = (p) => (p.item ? '{k}' : p.s !== undefined ? p.s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;') : `{v('${p.e}')}`);

/** The source files of a component. @param {any} root */
function sources(root) {
	/** @type {Record<string, string>} */
	const out = {};
	/** @param {any} c */
	const component = (c) => {
		/** @type {Set<string>} */
		const imports = new Set();
		/** @param {any[]} l */
		const list = (l) => l.map(node).join('');
		/** @param {any} n @returns {string} */
		const node = (n) => {
			if (n.text) return n.text.map(partSrc).join('');
			if (n.title) return `<title>${n.title.map(partSrc).join('')}</title>`;
			if (n.html) return `{@html v('${n.html}')}`;
			if (n.head) return `<svelte:head>${list(n.head)}</svelte:head>`;
			if (n.glob) {
				return `<svelte:${n.glob} ${n.its.map((/** @type {[string, string]} */ [k, e]) =>
					k === '@attach' ? `{@attach v('${e}')}` : `${k}={${k.startsWith('bind:') ? `() => v('${e}'), () => v('${e} set')` : `v('${e}')`}}`).join(' ')} />`;
			}
			if (n.comp) {
				imports.add(n.comp);
				component(n);
				return `<${n.comp} {v} />`;
			}
			if (n.kind === 'content') return list(n.bodies[0][1]);
			if (n.kind === 'if') return `{#if v('${n.block}')}${list(n.bodies[0][1])}${n.bodies[1][1].length ? `{:else}${list(n.bodies[1][1])}` : ''}{/if}`;
			if (n.kind === 'each') return `{#each v('${n.block}') as k (k)}${list(n.source)}{/each}`;
			if (n.kind === 'key') return `{#key v('${n.block}')}${list(n.bodies[0][1])}{/key}`;
			const attrs = n.attrs.map((/** @type {[string, any]} */ [k, a]) => (a.item ? ` ${k}={k}` : a.s !== undefined ? ` ${k}="${partSrc(a)}"` : ` ${k}={v('${a.e}')}`)).join('');
			if (n.dyn) return `<svelte:element this={'${n.el}'}${attrs}>${list(n.kids)}</svelte:element>`;
			return n.el === 'meta' || n.el === 'link' ? `<${n.el}${attrs} />` : `<${n.el}${attrs}>${list(n.kids)}</${n.el}>`;
		};
		const top = list(c.body);
		out[`${c.comp}.svelte`] = `<script>\n${[...imports].map((i) => `\timport ${i} from './${i}.svelte';\n`).join('')}\tlet { v } = $props();\n</script>\n\n${top}\n`;
	};
	component(root);
	return out;
}

/** The blocks of a template. @param {any[]} l @returns {any[]} */
const blocks = (l) => l.flatMap((n) => [
	...(n.block !== undefined ? [n] : []),
	...blocks(n.kids ?? n.head ?? n.body ?? []),
	...(n.bodies ?? []).flatMap((/** @type {[number, any[]]} */ b) => blocks(b[1]))
]);

/** An {@html} value, with its nodes. @param {string} source @param {any[]} nodes */
const markup = (source, ...nodes) => ({ source, nodes });

/** The values for the model. @param {any} root @param {Record<string, any>} env */
function env(root, env) {
	/** @type {any} */
	const out = { val: {}, sel: {}, html: {} };
	for (const [k, x] of Object.entries(env)) {
		if (x?.source !== undefined) out.html[k] = x.nodes.map((/** @type {any} */ n) => ({ ...n, attrs: n.attrs.map((/** @type {any} */ a) => [a[0], a[1].s]) }));
		else if (x === undefined) out.val[k] = { undefined: true };
		else if (!Array.isArray(x)) out.val[k] = x;
	}
	for (const b of blocks(root.body)) {
		const x = env[b.block];
		out.sel[b.block] = b.kind === 'content' ? [1] : b.kind === 'if' ? [x ? 1 : 0] : b.kind === 'key' ? [x] : x;
	}
	return out;
}

/** @param {any} x @returns {string} */
const js = (x) => (x === undefined ? 'undefined'
	: typeof x === 'string' ? `'${x.replace(/\\/g, '\\\\').replace(/'/g, "\\'")}'`
	: Array.isArray(x) ? `[${x.map(js).join(', ')}]`
	: x === null || typeof x !== 'object' ? JSON.stringify(x)
	: `{ ${Object.entries(x).map(([k, y]) => `${k}: ${js(y)}`).join(', ')} }`);
/** @param {Record<string, any>} env */
const jsEnv = (env) => js(Object.fromEntries(Object.entries(env).map(([k, x]) => [k, x?.source ?? x])));

/** @param {string} name @param {Record<string, string>} fs */
function put(name, fs) {
	for (const [f, c] of Object.entries(fs)) files.set(`${name}/${f}`, c);
}
const HEADER = '// Generated by tools/lean-packages/16-special-elements-07.js. Do not edit.\n';

/* ---------- the server ---------- */

/** @param {string} name @param {string[]} spec @param {string} description @param {any} root @param {Record<string, any>} values */
function server(name, spec, description, root, values) {
	const m = model({ name: root.comp, body: root.body, envs: [env(root, values)] });
	const headHtml = m.head + (m.title === null ? '' : `<title>${m.title.replace(/&/g, '&amp;').replace(/</g, '&lt;')}</title>`);
	put(name, {
		...sources(root),
		'main.svelte': `<script>\n\timport ${root.comp} from './${root.comp}.svelte';\n\tconst values = ${jsEnv(values)};\n\t/** Every evaluation of an expression of the template is logged. */\n\tconst v = (name) => {\n\t\tconsole.log(name);\n\t\treturn values[name];\n\t};\n</script>\n\n<${root.comp} {v} />\n`,
		'test.js': `${HEADER}import { defineTest } from '#harness';

/** The HTML without comments; the server may write \`/>\` for a void element. */
const plain = (html) => html.replace(/<!--.*?-->/gs, '').replace(/\\s*\\/>/g, '>');

export default defineTest({
	spec: ${js(spec)},
	description: ${js(description)},
	kind: 'runtime',
	modes: ['server'],
	testServer({ logs, html, head, assert }) {
		assert.deepEqual(logs, ${js(m.log.filter((/** @type {string} */ x) => x !== ''))});
		assert.equal(plain(html), ${js(m.body)});
		assert.equal(plain(head), ${js(headHtml)});
	}
});
`
	});
}

const TITLE = 'svelte-head.title.server';
server('title-order', [TITLE], 'Of the title elements of a component and of the components in its template, only the one rendered last is output, after the other head content: the svelte:head of a component is rendered before its other nodes',
	comp('Root', comp('First', head(meta('first', v('a')), title('first ', v('a')))), comp('Second', el('p', {}, [text('second')]), head(title('second ', v('b')), meta('second', v('b')))),
		head(title('root'), meta('root', v('a')))), { a: 'A', b: 'B' });
server('title-fragment', [TITLE], 'The title elements of a fragment are rendered after its other nodes, so a title element of svelte:head wins over one in a block that comes after it, and their expressions are evaluated last',
	comp('Root', head(title('outer ', v('a')), iff('c', [title('block ', v('b')), meta('in', v('b'))]), title('last ', v('d')), meta('after', v('a')))), { a: 1, b: 2, c: true, d: 3 });
server('title-element', [TITLE], 'A title element in a svelte:element in svelte:head is a title element: it outputs nothing at its place, and it is the title of the head when it is rendered last',
	comp('Root', comp('Inner', head(dyn('noscript', { id: v('i') }, [title('inner ', v('t')), meta('inner', v('m'))]))), head(title('outer ', v('o')), dyn('noscript', {}, [title('element ', v('e')), meta('outer', v('m'))]))),
	{ i: 'I', t: 'T', m: 'M', o: 'O', e: 'E' });
server('title-element-outer', [TITLE], 'A title element of svelte:head is rendered after one in a svelte:element that follows it, and its expression is evaluated last',
	comp('Root', head(title('outer ', v('o')), dyn('noscript', {}, [title('element ', v('e')), meta('in', v('m'))]))), { m: 'M', o: 'O', e: 'E' });
server('title-block', [TITLE], 'Only the title elements that are rendered count: a branch that is not rendered has no title, and of the items of an each block the last one wins',
	comp('Root', head(iff('c', [title('hidden ', v('a'))], [meta('else', v('a'))]), each('l', (k) => [title('item ', k, v('a'))]))), { a: '!', c: false, l: [3, 1, 2] });
server('title-values', [TITLE], 'The title text is escaped, and an expression tag gives the String of its value, or nothing for undefined and null',
	comp('Root', head(title(v('t'), ' & ', v('u'), v('z'), v('n'), v('b'), ' ', v('t')))), { t: '</title><b>&amp;', u: undefined, z: null, n: 0, b: false });
server('title-none', [TITLE], 'Without a rendered title element the head has none; an empty title text is output as an empty title element of the component rendered last',
	comp('Root', comp('Empty', head(title(v('e')))), head(title('x'), meta('m', v('a')))), { a: 'A', e: '' });
server('title-absent', [TITLE], 'Without a rendered title element the head has only the other content',
	comp('Root', head(meta('m', v('a')), iff('c', [title('t')])), el('p', {}, [text(v('a'))])), { a: 'A', c: false });

const GLOBALS = {
	window: { onresize: 'w1', 'bind:scrollY': 'w2', 'bind:online': 'w3', 'use:act': 'w4', '@attach': 'w5' },
	document: { onvisibilitychange: 'd1', 'bind:activeElement': 'd2', 'use:act': 'd3', '@attach': 'd4' },
	body: { onmouseenter: 'b1', 'use:act': 'b2', '@attach': 'b3' }
};
for (const [g, its] of Object.entries(GLOBALS)) {
	server(g, [`svelte-${g}.server`, 'svelte-window.no-output'], `The server outputs nothing for svelte:${g} and evaluates none of its attribute, binding, action and attachment expressions, and it evaluates the expressions around it in order`,
		comp('Root', el('p', { title: v('a') }, [text(v('b'))]), glob(g, its), comp('Inner', glob(g, its), text(v('c')), head(meta('m', v('d'))))), { a: 1, b: 2, c: 3, d: 4 });
}

/* ---------- hydration ---------- */

/**
 * @param {string} name @param {string[]} spec @param {string} description @param {any} root
 * @param {Record<string, any>[]} envs the values at first and after each update
 * @param {{ head?: Record<string, any> | null, dev?: boolean, mounted?: boolean }} [options] head: the values for which the head in the document
 *   was rendered (the body is that of the first values), or null for no head; mounted: the component is also mounted into an empty target
 */
function hydration(name, spec, description, root, envs, { head: headEnv = envs[0], dev = false, mounted = false } = {}) {
	const full = envs.reduce((/** @type {any[]} */ a, e) => [...a, { ...a.at(-1), ...e }], []);
	const other = headEnv && headEnv !== envs[0] ? { ...envs[0], ...headEnv } : headEnv;
	const before = [el('meta', { name: 'page-before' })];
	const after = [el('meta', { name: 'page-after' })];
	const tree = (/** @type {any} */ n) => ({ el: n.el, attrs: n.attrs.map((/** @type {any} */ a) => [a[0], a[1].s]) });
	const m = model({ name: root.comp, body: root.body, envs: full.map((e) => env(root, e)), before: before.map(tree), after: after.map(tree),
		...(headEnv === envs[0] ? {} : { head: headEnv && env(root, /** @type {any} */ (other)) }) });
	if (m.warned) throw new Error(`${name}: the model does not hydrate`);
	const updates = envs.slice(1);
	put(name, {
		...sources(root),
		'main.svelte': `<script>
	import { render } from 'svelte/server';
	import { hydrate, ${mounted ? 'mount, ' : ''}unmount, flushSync } from 'svelte';
	import ${root.comp} from './${root.comp}.svelte';

	const values = $state(${jsEnv(envs[0])});
	const v = (name) => values[name];
	export const api = { hydrate, ${mounted ? 'mount, ' : ''}unmount, flushSync, values, v, Component: ${root.comp} };

	// The harness renders this component on the server before it hydrates it, so the server-side instance runs
	// first and renders ${root.comp}; the client-side instance skips this.
	globalThis.__pkg16_07 ??= {
		body: render(${root.comp}, { props: { v } }).body,
		head: ${headEnv === null ? "''" : headEnv === envs[0] ? `render(${root.comp}, { props: { v } }).head` : `render(${root.comp}, { props: { v: (name) => (${jsEnv(/** @type {any} */ (other))})[name] } }).head`}
	};
</script>

<p>main</p>
`,
		'test.js': `${HEADER}import { defineTest } from '#harness';

const updates = [${updates.map(jsEnv).join(', ')}];
/** The document that the model gives after hydration and after each update; \`old\` are the numbers of the elements in the
 *  server output, null for a new one. */
const steps = [
${m.steps.map((/** @type {any} */ s) => `\t${js({ head: s.head, headOld: s.headOld, body: s.body, bodyOld: s.bodyOld, title: s.title })}`).join(',\n')}
];
const end = ${js({ head: m.end.head, body: m.end.body })};

const plain = (html) => html.replace(/<!--.*?-->/gs, '');

export default defineTest({
	spec: ${js(spec)},
	description: ${js(`${description} (hydrate only: the server output of a component is placed in the document by the test)`)},
	kind: 'runtime',${dev ? '\n\tcompileOptions: { dev: true },' : ''}
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document }) {
		const { hydrate, ${mounted ? 'mount, ' : ''}unmount, flushSync, values, v, Component } = instance.api;
		const { body, head } = globalThis.__pkg16_07;
		delete globalThis.__pkg16_07;

		// what the harness has in document.head does not belong to the test
		for (const t of document.head.querySelectorAll('title')) t.remove();
${mounted ? `
		const fresh = document.createElement('div');
		const headNodes = document.head.childNodes.length;
		const outside = document.body.childNodes.length;
		const mounted = mount(Component, { target: fresh, props: { v } });
		flushSync();
		assert.equal(plain(fresh.innerHTML), ${js(m.mounted)}, 'after mount');
		assert.equal(document.head.childNodes.length, headNodes);
		assert.equal(document.body.childNodes.length, outside);
		await unmount(mounted);

` : ''}		const others = new Set(document.head.childNodes);
		const ours = () => [...document.head.children].filter((e) => !others.has(e));
		const contents = () => ours().filter((e) => e.localName !== 'title');
		const all = (list) => list.flatMap((e) => [e, ...e.querySelectorAll('*')]);

		document.head.insertAdjacentHTML('beforeend', \`<meta name="page-before">\${head}<meta name="page-after">\`);
		const target = document.createElement('div');
		target.innerHTML = body;
		document.body.appendChild(target);
		const headOld = all(contents());
		const bodyOld = all([...target.children]);
		const titleOld = document.head.querySelector('title');

		const number = (old, list) => list.map((e) => (old.includes(e) ? old.indexOf(e) : null));
		const state = () => ({
			head: contents().map((e) => plain(e.outerHTML)).join(''),
			headOld: number(headOld, all(contents())),
			body: plain(target.innerHTML),
			bodyOld: number(bodyOld, all([...target.children]))
		});
		const compare = (what, { title, ...expected }) => {
			assert.deepEqual(state(), expected, what);
			const titles = [...document.head.querySelectorAll('title')];
			assert.deepEqual(titles.map((t) => [t.textContent, t === titleOld]), title ? [title] : [], \`title \${what}\`);
		};

		const exports = hydrate(Component, { target, props: { v } });
		flushSync();
		compare('after hydration', steps[0]);
		updates.forEach((update, i) => {
			Object.assign(values, update);
			flushSync();
			compare(\`after update \${i + 1}\`, steps[i + 1]);
		});

		await unmount(exports);
		assert.equal(contents().map((e) => plain(e.outerHTML)).join(''), end.head);
		assert.equal(plain(target.innerHTML), end.body);
		for (const e of ours()) e.remove();
		target.remove();
	}
});
`
	});
}

const HYDRATE = 'svelte-head.hydrate';
const MISSING = 'svelte-head.hydrate.missing';
const Inner = comp('Inner', el('i', {}, [text(v('a'))]), head(meta('inner', v('a'))));

hydration('hydrate-values', [HYDRATE], 'Hydration keeps the server-rendered head content of a component with two instances and the title element, creates no copy, and updates apply to these nodes; the nodes around them stay',
	comp('Root', Inner, el('p', { title: v('b') }, [text(v('a'), '-', v('b'))]), Inner, head(meta('root', v('b')), title('t ', v('a')), el('link', { rel: 'x', title: v('a') }))),
	[{ a: '1', b: '2' }, { a: '3' }, { b: undefined }, { a: '4', b: '5' }]);
hydration('hydrate-blocks', [HYDRATE], 'Hydration keeps the server-rendered head content of if, each and key blocks; an update creates and removes only the nodes of the branches that change, at their place',
	comp('Root', head(iff('c', [meta('yes', v('a'))], [meta('no', v('a'))]), each('l', (k) => [meta('item', k), el('link', { rel: v('a') })]), key('k', [meta('key', v('a'))]), meta('end', v('a')))),
	[{ a: '1', c: true, l: [1, 2, 3], k: 1 }, { a: '2' }, { l: [3, 1, 4] }, { c: false, k: 2 }, { l: [], c: true, a: '3' }]);
hydration('hydrate-html', [HYDRATE], 'Hydration keeps the server-rendered nodes of an {@html} tag in head content; only a change of its value replaces them',
	comp('Root', head(meta('first', v('a')), html('h'), meta('last', v('a')))),
	[{ a: '1', h: markup('<meta name="h1"><meta name="h2">', el('meta', { name: 'h1' }), el('meta', { name: 'h2' })) }, { a: '2' }, { h: markup('<meta name="h3">', el('meta', { name: 'h3' })) }]);
hydration('hydrate-nested', [HYDRATE], 'Hydration keeps the server-rendered nodes of components in the content of svelte:head, also with a component in a block in them; updates apply to them',
	comp('Root', head(meta('root', v('a')), comp('Mid', meta('mid', v('a')), iff('c', [comp('Leaf', meta('leaf', v('a')))])), meta('end', v('a')))),
	[{ a: '1', c: true }, { a: '2' }, { c: false }, { a: '3', c: true }]);
hydration('hydrate-instances', [HYDRATE], 'Hydration of instances in each and if blocks: each instance keeps its own head content; the head content of a removed instance is removed, that of a new one is appended, and the others stay in place',
	comp('Root', each('l', (k) => [comp('Item', el('b', {}, [text(v('a'))]), head(meta('item', v('a'))))]), iff('c', [comp('Extra', el('u', {}, [text('extra')]), head(meta('extra', v('a')), title('extra ', v('a'))))]), head(meta('root', v('a')))),
	[{ a: '1', l: [1, 2, 3], c: true }, { l: [1, 3], a: '2' }, { c: false, l: [3, 1] }, { l: [3, 1, 4] }, { c: true, a: '3' }]);
hydration('no-output', ['svelte-window.no-output', HYDRATE], 'svelte:window, svelte:document and svelte:body add no node: the mounted component has the other nodes only, the hydrated component has the server-rendered nodes only, and so it stays when values change',
	comp('Root', glob('window', { onresize: 'f' }), el('p', {}, [text(v('a'))]), glob('document', { onclick: 'f' }), comp('Inner', glob('body', { onclick: 'f' }), glob('window', { onclick: 'f' }), el('i', {}, [text(v('a'))])), glob('body', { onclick: 'f' }), text('end')),
	[{ a: '1' }, { a: '2' }], { mounted: true });

const two = comp('Root', Inner, iff('more', [Inner]), el('p', {}, [text(v('a'))]), head(meta('root', v('a')), iff('c', [title('t ', v('a')), meta('if', v('a'))])));
hydration('missing-all', [MISSING], 'Without the server-rendered head in the document, hydration creates the head content of all instances once, after the nodes of the head, keeps the body, and emits no warning (development mode); the content is updated and removed',
	two, [{ a: '1', more: true, c: true }, { a: '2' }, { c: false, more: false }], { head: null, dev: true });
hydration('missing-instance', [MISSING, HYDRATE], 'When the head content of the second of two instances of a component is missing, the first one keeps its server-rendered nodes and the content of the second is created after the nodes of the head, without a warning (development mode)',
	two, [{ a: '1', more: true, c: true }, { a: '2' }, { more: false }, { more: true, a: '3' }], { head: { more: false }, dev: true });
hydration('missing-component', [MISSING, HYDRATE], 'When the head content of one component is missing, that of the others is still used: the missing one is created after the nodes of the head, without a warning (development mode)',
	comp('Root', iff('more', [comp('Lost', el('u', {}, [text(v('a'))]), head(each('l', (k) => [meta('lost', k)]), meta('end', v('a'))))]), Inner, head(meta('root', v('a')))),
	[{ a: '1', more: true, l: [1, 2] }, { l: [2, 3, 1] }, { a: '2', l: [3] }], { head: { more: false }, dev: true });

/* ---------- write or check ---------- */

/** @param {string} dir @param {string} [prefix] @returns {string[]} */
function list(dir, prefix = '') {
	if (!fs.existsSync(dir)) return [];
	return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) =>
		e.isDirectory() ? list(path.join(dir, e.name), `${prefix}${e.name}/`) : [prefix + e.name]);
}
const existing = list(OUT);
if (check) {
	const problems = [
		...[...files].filter(([f, c]) => !existing.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== c).map(([f]) => `missing or different: ${f}`),
		...existing.filter((f) => !files.has(f)).map((f) => `extra: ${f}`)
	];
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of existing) if (!files.has(f)) fs.unlinkSync(path.join(OUT, f));
	for (const [f, c] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), c);
	}
	for (const e of fs.existsSync(OUT) ? fs.readdirSync(OUT, { withFileTypes: true }) : []) {
		if (e.isDirectory() && fs.readdirSync(path.join(OUT, e.name)).length === 0) fs.rmdirSync(path.join(OUT, e.name));
	}
}
console.log(`${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests`);
