#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-15) for the result of `render` of
 * `svelte/server` (conformance.profile.ssr): the `body` and the `head` of a component with any construct
 * of the template language. The expected results come from the Lean model of the package 00-front-15
 * (Annex D.7): the command `ssr-profile` (SvelteSSR/Pkg00Front15Command.lean) renders a program given as
 * JSON, and this script writes the same program as Svelte source.
 *
 * Each test reads the result and awaits it, and compares the parsed HTML, the exception and what the
 * expressions logged.
 *
 *   node tools/lean-packages/00-front-15.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from './lib/exec-model.js';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '00-front-15';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/**
 * @typedef {{ name: string, script?: any[][], body: any[][], css?: { source: string, output: string }, legacy?: boolean }} Comp
 * @typedef {{ comps: Comp[], props?: Record<string, string>, transform?: string }} Program
 */

/** The program as the model reads it: a `silent` node without the name of its element. @param {any} n @returns {any} */
const plain = (n) => (Array.isArray(n) ? (n[0] === 'silent' ? n.slice(0, 2) : n).map(plain) : n);

/** The scope class of a component with styles; the comparison of HTML removes such classes. */
const HASH = 'svelte-h1';

/** @param {Program} p @param {'sync' | 'async'} mode */
function model(p, mode) {
	const input = {
		comps: p.comps.map((c) => ({ name: c.name, script: c.script ?? [], body: plain(c.body), ...(c.css && { css: c.css.output, hash: HASH }) })),
		props: p.props ?? {},
		mode,
		...(p.transform && { transform: p.transform })
	};
	const out = JSON.parse(execFileSync(BIN, ['ssr-profile'], { input: JSON.stringify(input), encoding: 'utf8', timeout: 20000 }));
	if (!('body' in out) && !('throws' in out)) throw new Error(`ssr-profile: ${JSON.stringify(out)}`);
	// the markers of the model stay in the text: the test parses it, and a comment removed before that would change what the
	// parser does with a line feed after it, and would hide a comment that the parser reads as text
	const r = 'body' in out ? { body: out.body, head: out.head } : { throws: out.throws };
	// after an exception in async mode, whether other parts are evaluated is implementation-defined
	return 'throws' in r && mode === 'async' ? r : { ...r, logs: out.logs };
}

/* ---------- Svelte source ---------- */

const js = (/** @type {string} */ s) => `'${s.replace(/[\\']/g, '\\$&').replace(/\n/g, '\\n')}'`;
const escape = (/** @type {string} */ s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/\{/g, '&#123;').replace(/"/g, '&quot;');
const parts = (/** @type {any[]} */ ps) => ps.map((p) => (typeof p === 'string' ? escape(p) : `{${p.e}}`)).join('');

/** @param {any[] | null} v */
const value = (v) => (v === null ? '' : v.length === 1 && typeof v[0] !== 'string' ? `={${v[0].e}}` : `="${parts(v)}"`);

/** @param {any[]} i */
function item(i) {
	switch (i[0]) {
		case 'attr': return i[1] + value(i[2]);
		case 'class': case 'style': return i[0] + value(i[1]);
		case 'class:': return `class:${i[1]}={${i[2]}}`;
		case 'style:': return `style:${i[1]}${i[3] ? '|important' : ''}${value(i[2])}`;
		case 'on': return `on${i[1]}={${i[2]}}`;
		case 'spread': return `{...${i[1]}}`;
		case 'bind': return `bind:${i[1]}={${i.slice(2).join(', ')}}`;
		case 'quiet': return i[1];
	}
	throw new Error('unknown item ' + JSON.stringify(i));
}

const VOID = new Set(['input', 'br', 'img', 'meta']);
const start = (/** @type {string} */ tag, /** @type {any[][]} */ items, /** @type {string[]} */ more = []) => `<${[tag, ...items.map(item), ...more].join(' ')}`;
const all = (/** @type {any[][]} */ ns) => ns.map((n) => node(n)).join('');
const tag = (/** @type {string} */ name, /** @type {any[][]} */ items, /** @type {any[][]} */ ns, /** @type {string[]} */ more = []) =>
	`${start(name, items, more)}>${all(ns)}</${name}>`;

/** The `let:` directives for the pattern of a slot content. @param {string} ps */
const lets = (ps) => (ps ? ps.replace(/[{} ]/g, '').split(',').map((x) => `let:${x}`) : []);

/** @param {any[]} n @param {string[]} [custom] custom properties for a component element @returns {string} */
function node(n, custom = []) {
	switch (n[0]) {
		case 'text': return parts(n.slice(1));
		case 'html': return `{@html ${n[1]}}`;
		case 'el': {
			const name = n[1].replace(/^(svg|math):/, '');
			if (name === 'style') return `<style>${n[3][0][1]}</style>`;
			return VOID.has(name) ? `${start(name, n[2])} />` : tag(name, n[2], n[3]);
		}
		case 'dyn': return tag('svelte:element', [], n[3], [`this={${n[1]}}`, ...n[2].map(item)]);
		case 'if': return `{#if ${n[1]}}${all(n[2])}${n[3].length ? `{:else}${all(n[3])}` : ''}{/if}`;
		case 'each': return `{#each ${n[1]}${n[2] ? ` as ${n[2]}` : ''}${n[3] ? `, ${n[3]}` : ''}${n[4] ? ` (${n[4]})` : ''}}${all(n[5])}${n[6].length ? `{:else}${all(n[6])}` : ''}{/each}`;
		case 'key': return `{#key ${n[1]}}${all(n[2])}{/key}`;
		case 'await': return `{#await ${n[1]}}${all(n[2])}{:then${n[3] ? ` ${n[3]}` : ''}}${all(n[4])}{/await}`;
		case 'snippet': return n[1].startsWith('slot:')
			? tag('svelte:fragment', [], n[3], [`slot="${n[1].slice(5)}"`, ...lets(n[2])])
			: `{#snippet ${n[1]}(${n[2]})}${all(n[3])}{/snippet}`;
		case 'const': return `{@const ${n[1]} = ${n[2]}}`;
		case 'decl': return `{let ${n[1]} = ${n[2]}}`;
		case 'debug': return `{@debug ${n.slice(1).join(', ')}}`;
		case 'render': return `{@render ${n[1]}${n[3] ? '?.' : ''}(${n[2].join(', ')})}`;
		case 'comp': return tag(n[1], n[3], n[4], [...custom, ...lets(n[5])]);
		case 'slot': return tag('slot', n[2], n[3], n[1] === 'default' ? [] : [`name="${n[1]}"`]);
		case 'wrap': return node(n[3][0], n[2].map((/** @type {[string, any]} */ [k, v]) => k + value(v)));
		case 'boundary': {
			const at = [['pending', n[1]], ['failed', n[2]]].flatMap(([k, p]) => (p?.e ? [`${k}={${p.e}}`] : []));
			return tag('svelte:boundary', [], n[3], at);
		}
		case 'head': return tag('svelte:head', [], n[1]);
		case 'title': return `<title>${parts(n.slice(1))}</title>`;
		case 'silent': return `${start(n[2], n[1])} />`;
		case 'comment': return `<!--${n[1]}-->`;
	}
	throw new Error('unknown node ' + JSON.stringify(n));
}

/** @param {any[]} s @param {boolean} legacy */
function statement(s, legacy) {
	switch (s[0]) {
		case 'props': return legacy
			? s[1].map((/** @type {any[]} */ [n, d]) => `export let ${n}${d === null ? '' : ` = ${d}`};`).join('\n\t')
			: `let { ${s[1].map((/** @type {any[]} */ [n, d, b]) => (b ? `${n} = $bindable(${d ?? ''})` : d === null ? n : `${n} = ${d}`)).join(', ')} } = $props();`;
		case 'state': return `let ${s[1]} = ${legacy ? s[2] : `$state(${s[2]})`};`;
		case 'let': return `const ${s[1]} = ${s[2]};`;
		case 'run': return `${s[1]};`;
		case 'destroy': return `onDestroy(() => ${s[1]});`;
	}
	throw new Error('unknown statement ' + JSON.stringify(s));
}

const FUNCTIONS = ['log', 'boom', 'ok', 'bad', 'raw', 'act'];

/** @param {Comp} c @param {Program} p */
function component(c, p) {
	const script = (c.script ?? []).map((s) => statement(s, !!c.legacy));
	const body = c.body.map((n) => node(n)).join('');
	const text = script.join('\n') + body;
	const used = FUNCTIONS.filter((f) => new RegExp(`\\b${f}\\b`).test(text));
	const lines = [
		...(/onDestroy/.test(text) ? [`import { onDestroy } from 'svelte';`] : []),
		...(used.length ? [`import { ${used.join(', ')} } from './helpers.js';`] : []),
		...p.comps.filter((d) => new RegExp(`\\b${d.name}\\b`).test(text)).map((d) => `import ${d.name} from './${d.name}.svelte';`)
	];
	const out = [...lines, ...(lines.length && script.length ? [''] : []), ...script].map((l) => (l ? `\t${l}` : ''));
	return `${c.css ? '<svelte:options css="injected" />\n\n' : ''}${out.length ? `<script>\n${out.join('\n')}\n</script>\n\n` : ''}${body}\n${c.css ? `\n<style>\n\t${c.css.source}\n</style>\n` : ''}`;
}

const HELPERS = `// Generated by tools/lean-packages/${KEY}.js. Do not edit.
import { createRawSnippet } from 'svelte';

/** Log a label and return the value. */
export function log(label, value) {
	console.log(label);
	return value;
}

export function boom(value) {
	throw value;
}

export const ok = (value) => Promise.resolve(value);

/** A rejected Promise that is not reported as unhandled. */
export function bad(value) {
	const promise = Promise.reject(value);
	promise.catch(() => {});
	return promise;
}

export const raw = (html) => createRawSnippet(() => ({ render: () => html }));

/** An action, transition and attachment that must not run on the server. */
export function act() {
	console.log('act');
	return {};
}
`;

const plainThrown = `/** What was thrown: the code of a Svelte runtime error, the name of a TypeError, or the value. */
function thrown(e) {
	const code = /svelte\\.dev\\/e\\/(\\w+)/.exec(e?.message)?.[1];
	return code ? { code } : e instanceof TypeError ? 'TypeError' : e;
}`;

/**
 * @param {string} name @param {string[]} spec @param {string} description @param {Program} p
 * @param {{ experimental?: boolean, compile?: Record<string, any>, isolate?: string }} [o] `isolate`: why the test needs a worker of its own
 */
function test(name, spec, description, p, o = {}) {
	const expected = { sync: model(p, 'sync'), async: model(p, 'async') };
	for (const c of p.comps) files.set(`${name}/${c.name}.svelte`, component(c, p));
	files.set(`${name}/helpers.js`, HELPERS);
	const options = [
		...(p.props ? [`props: { ${Object.entries(p.props).map(([k, v]) => `${k}: ${v}`).join(', ')} }`] : []),
		...(p.transform ? [`transformError: ${p.transform}`] : [])
	];
	const used = FUNCTIONS.filter((f) => new RegExp(`\\b${f}\\b`).test(options.join()));
	files.set(`${name}/main.svelte.js`, `// Generated by tools/lean-packages/${KEY}.js. Do not edit.
import { render } from 'svelte/server';
import App from './${p.comps[0].name}.svelte';
${used.length ? `import { ${used.join(', ')} } from './helpers.js';\n` : ''}
${plainThrown}

/** Render the component, and read or await the result. */
export async function run(mode) {
	const logs = [];
	const { log: original } = console;
	// a debug tag logs an object with the values of its variables
	console.log = (v) => logs.push(v !== null && typeof v === 'object' ? { debug: Object.values(v) } : v);
	try {
		const result = render(App${options.length ? `, { ${options.join(', ')} }` : ''});
		const { head, body } = mode === 'sync' ? result : await result;
		return { head, body, logs };
	} catch (e) {
		return { throws: thrown(e), logs };
	} finally {
		console.log = original;
	}
}
`);
	const compile = { ...o.compile, ...(o.experimental && { experimental: { async: true } }) };
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js. Do not edit.
import { defineTest } from '#harness';

const EXPECTED = ${JSON.stringify(expected, null, '\t')};

/** The elements of HTML, with only the rules of a style element, without white space and scope classes. */
function parse(html) {
	const t = document.createElement('template');
	t.innerHTML = html;
	for (const e of t.content.querySelectorAll('style')) {
		const rules = e.textContent.replace(/\\/\\*[^]*?\\*\\//g, '').replace(/\\.svelte-[a-z0-9]+/g, '').replace(/[\\s;]/g, '');
		e.replaceWith(Object.assign(document.createElement('style'), { textContent: rules }));
	}
	// whether the last declaration ends with a semicolon does not matter
	for (const e of t.content.querySelectorAll('[style]')) e.setAttribute('style', e.getAttribute('style').replace(/;\\s*$/, ''));
	return t;
}

/** The texts in which white space counts. */
const exact = (t) => [...t.content.querySelectorAll('pre, textarea, title')].map((e) => e.textContent);

/** The comments of the source. */
const kept = (t) => t.innerHTML.match(/<!--keep[^<>]*-->/g) ?? [];

export default defineTest({
	spec: [${['conformance.profile.ssr', ...spec].map((s) => `'${s}'`).join(', ')}],
	description: ${js(description)},
	kind: 'runtime',
	modes: ['server'],${o.isolate ? `\n\tisolate: true, // ${o.isolate}` : ''}${Object.keys(compile).length ? `\n\tcompileOptions: ${JSON.stringify(compile).replace(/"(\w+)":/g, ' $1: ').replace(/}/g, ' }')},` : ''}
	async testServer({ module, assert }) {
		for (const [mode, expected] of Object.entries(EXPECTED)) {
			const actual = await module.run(mode);
			assert.deepEqual(actual.throws, expected.throws, \`\${mode}: exception\`);
			if ('logs' in expected) assert.deepEqual(actual.logs, expected.logs, \`\${mode}: log\`);
			for (const key of ['body', 'head']) {
				if (!(key in expected)) continue;
				const [a, e] = [parse(actual[key]), parse(expected[key])];
				assert.htmlEqual(a.innerHTML, e.innerHTML, \`\${mode}: \${key}\`);
				assert.deepEqual(exact(a), exact(e), \`\${mode}: exact texts of the \${key}\`);
				assert.deepEqual(kept(a), kept(e), \`\${mode}: comments of the \${key}\`);
			}
		}
	}
});
`);
}

/* ---------- Programs ---------- */

const T = (/** @type {any[]} */ ...ps) => ['text', ...ps];
const E = (/** @type {string} */ e) => ({ e });
const el = (/** @type {string} */ t, /** @type {any[][]} */ items, /** @type {any[][]} */ ...ks) => ['el', t, items, ks];
const attr = (/** @type {string} */ n, /** @type {any[]} */ ...v) => ['attr', n, v.length ? v : null];
/** A component element. @param {string} n @param {any[][]} items @param {any[][]} ks */
const comp = (n, items = [], ...ks) => ['comp', n, false, items, ks, ''];
const dynamic = (/** @type {string} */ n, /** @type {any[][]} */ items = [], /** @type {any[][]} */ ...ks) => ['comp', n, true, items, ks, ''];

test('text-and-elements', ['ssr.output.body', 'ssr.output.markers', 'text.server.escape', 'markup.element.server', 'html-tag.server'],
	'text, expression tags, HTML tags and elements in the HTML and SVG namespaces', {
		comps: [{
			name: 'App',
			script: [['props', [['a', null, false], ['n', null, false]]], ['state', 's', `'<i>&amp;</i>'`]],
			body: [
				el('p', [], T('a < b & c ', E('a'), E('n'), E('null'), E('undefined'), E('false'), E('0'), E('[1, null, 2]'))),
				el('div', [], ['html', 's'], T('-'), ['html', 'n']),
				el('pre', [], T(' a\n', E(`'\\n x'`))),
				el('br', []),
				el('div', [], el('style', [], T('p > a { color: red }'))),
				el('svg:svg', [], el('svg:circle', [attr('r', E('n + 1'))]), el('svg:text', [], T(E('s')))),
				T(E('s'))
			]
		}],
		props: { a: `'"<b>"'`, n: '4' }
	});

test('start-tags', ['attr.server.serialize', 'attr.server.escape', 'attr.class.server', 'attr.style.server', 'event.server.omitted', 'use.server', 'transition.server', 'attach.server'],
	'attributes, spread attributes, class and style directives; event handlers, actions, transitions and attachments are not evaluated', {
		comps: [{
			name: 'App',
			script: [['state', 'o', `{ title: 'T"&', hidden: true, 'data-n': 1, id: null }`], ['state', 'on', 'true'], ['state', 'off', 'false']],
			body: [
				el('p', [attr('title', 'a', E('log(1, 2)'), '<"'), attr('hidden', E('off')), attr('id', E('undefined')), attr('lang', E(`''`)), attr('data-x'), attr('aria-label', 'x')], T('1')),
				el('p', [attr('hidden', 'x'), attr('translate', E('false'))], T('static')),
				el('p', [attr('title', 'x'), ['spread', 'o'], attr('data-n', E(`log('n', 2)`))], T('2')),
				el('p', [['class', [E(`['a', { b: on, c: off }]`)]], ['class:', 'd', 'on'], ['class:', 'a', 'off']], T('3')),
				el('p', [['class', ['k ', E('off')]], ['class:', 'z', 'on']], T('4')),
				el('p', [['style', ['color: red; top: 0']], ['style:', 'color', [E(`'blue'`)], false], ['style:', '--v', ['1'], true], ['style:', 'left', [E('null')], false]], T('5')),
				el('button', [['on', 'click', `() => log('click')`], ['quiet', 'use:act'], ['quiet', 'transition:act'], ['quiet', `{@attach boom('attached')}`], attr('disabled', E('on')), ['quiet', 'use:act={boom(1)}']], T('6'))
			]
		}]
	});

test('form-elements', ['html.textarea.server', 'html.select.server', 'html.select.server-compare', 'bind.server.function', 'bind.server.omitted', 'bind.server.group'],
	'bindings, the content of a textarea and the chosen options of select elements, also through blocks and components', {
		comps: [{
			name: 'App',
			script: [['state', 'v', `'<b>'`], ['state', 'two', '2'], ['state', 'list', `['x', 'y']`], ['state', 'yes', 'true'], ['state', 'r', 'null']],
			body: [
				el('input', [['bind', 'value', 'v'], ['quiet', 'bind:this={r}']]),
				el('input', [attr('type', 'checkbox'), ['bind', 'checked', 'yes']]),
				el('input', [attr('type', 'checkbox'), attr('value', 'y'), ['bind', 'group', 'list']]),
				el('input', [attr('type', 'radio'), attr('value', E('2')), ['bind', 'group', 'two']]),
				el('input', [attr('type', 'radio'), attr('value', E(`'2'`)), ['bind', 'group', 'two']]),
				el('input', [['bind', 'value', `() => log('get', v)`, `(x) => (v = x)`]]),
				el('div', [attr('contenteditable'), ['bind', 'textContent', 'v']]),
				el('div', [attr('contenteditable'), ['bind', 'innerHTML', 'v']]),
				el('video', [['bind', 'paused', 'yes']]),
				el('textarea', [attr('value', E(`log('value', '<x>\\n')`)), attr('title', E(`log('title', 't')`))]),
				el('textarea', [['bind', 'value', 'v']]),
				el('textarea', [['bind', 'value', `() => log('area', v)`, `(x) => (v = x)`], attr('title', E(`log('area title', 't')`))]),
				el('div', [attr('contenteditable'), ['bind', 'innerText', `() => log('edit', v)`, `(x) => (v = x)`], attr('title', E(`log('edit title', 't')`))]),
				el('select', [attr('value', E('two'))], el('option', [attr('value', E(`'2'`))], T('no')), ['if', 'yes', [comp('Options')], []]),
				el('select', [['bind', 'value', 'v']], el('option', [], T('a')), el('option', [], T(E('v')))),
				el('select', [attr('multiple'), attr('value', E('list'))], ['each', `['w', 'x', 'y']`, 'o', null, null, [el('option', [], T(E('o')))], []])
			]
		}, {
			name: 'Options',
			body: [el('option', [attr('value', E('1'))], T('one')), el('option', [attr('value', E('2'))], T('two'))]
		}]
	});

test('blocks', ['if.server', 'each.server', 'each.server.key', 'key.server', 'key.server.no-evaluation', 'await.server.pending', 'await.server.value'],
	'if, each, key and await blocks, with patterns, indices, fallbacks and nesting', {
		comps: [{
			name: 'App',
			script: [
				['state', 'rows', `[{ id: 1, tags: ['a', 'b'] }, { id: 2, tags: [] }, { id: 3 }]`], ['state', 'none', '[]'], ['state', 'k', '3'],
				['let', 'slow', 'ok(1)'], ['let', 'rejected', `bad('r')`]
			],
			body: [
				['if', `log('t', k > 5)`, [T('big')], [['if', 'k === 3', [el('b', [], T('three'))], [T('other')]]]],
				['if', '0', [T('zero')], []],
				el('ul', [], ['each', `log('rows', rows)`, `{ id, tags = ['-'] }`, 'i', `boom('key')`, [
					el('li', [attr('title', E('id'))], T(E('i'), ':'), ['each', 'tags', 't', null, null, [T('[', E('t'), E('k'), ']')], [T('empty')]])
				], []]),
				['each', 'none', 'x', null, null, [T(E('x'))], [el('i', [], T('nothing'))]],
				['each', 'null', 'x', null, null, [T(E('x'))], [el('i', [], T('null'))]],
				['each', '[7, 8]', null, 'n', null, [T(E('n'))], []],
				['each', `'ab'`, 'c', null, null, [el('s', [], T(E('c')))], []],
				['key', `boom('never')`, [T('keyed')]],
				['await', 'slow', [T('pending')], 'v', [T(E('v'))]],
				['await', 'rejected', [T('also pending')], 'v', [T(E('v'))]],
				['await', `log('now', { p: 5 })`, [T('no')], '{ p, q = p + 1 }', [T(E('p'), E('q'))]]
			]
		}]
	});

test('tags-and-snippets', ['debug.server', 'render.server', 'snippet.server', 'snippet.raw.server', 'ssr.single-pass'],
	'const, declaration, debug and render tags, snippets that are closures, recursive or raw, and the order of evaluation', {
		comps: [{
			name: 'App',
			script: [['state', 's', '1'], ['state', 'missing', 'null'], ['let', 'markup', `raw(log('raw', ' <em>raw</em> '))`]],
			body: [
				['if', 'true', [
					['debug', 's', 'c'],
					T(E(`log('first', 'x')`)),
					['snippet', 'show', 'a, { b } = { b: 9 }', [el('u', [], T(E('a'), E('b'), E('c')))]],
					['render', 'show', [`log('arg', 5)`, `{ b: 6 }`], false],
					['render', 'show', ['7'], false],
					['const', 'c', `log('const', s + 1)`],
					['const', '{ d }', `log('second', { d: c + 1 })`],
					T(E('d'))
				], []],
				['render', 'missing', [`boom('argument')`], true],
				['render', 'markup', [], false],
				['snippet', 'count', 'n', [T(E('n')), ['if', 'n > 0', [['render', 'count', ['n - 1'], false]], []]]],
				['render', 'count', ['3'], false]
			]
		}]
	});

test('components', ['component.dynamic.server', 'component.props.children', 'component.props.snippets', 'component.props.attribute-value', 'css.custom-property.server', 'lifecycle.ondestroy.server'],
	'props, content, snippets and custom properties of component elements, dynamic components, and onDestroy callbacks', {
		comps: [{
			name: 'App',
			script: [['state', 'o', `{ a: 'spread', b: log('o', 2) }`], ['state', 'Any', 'Child'], ['state', 'Null', 'null'], ['destroy', `log('app gone')`], ['run', `log('app')`]],
			body: [
				comp('Child', [attr('a', E(`log('a', 1)`)), ['spread', 'o'], attr('c', 'x', E('3'))], T('content ', E('o.b'))),
				comp('Child', [['spread', 'o'], attr('a')], ['snippet', 'row', 'x', [el('td', [], T(E('x'), E('o.a')))]]),
				comp('Child', []),
				dynamic('Any', [attr('a', E(`'dynamic'`))]),
				dynamic('Null', [attr('a', E(`boom('no')`))], T('never')),
				['wrap', 'html', [['--x', [E(`'1px'`)]], ['--y', [E('null')]], ['--z', ['a', E('2')]]], [comp('Child', [])]],
				el('div', [], el('svg:svg', [], ['wrap', 'svg', [['--x', ['red']]], [comp('Shape', [])]])),
				el('math:math', [], ['wrap', 'mathml', [['--x', ['red']]], [comp('Formula', [])]])
			]
		}, {
			name: 'Child',
			script: [['props', [['a', `log('fallback', 'A')`, false], ['b', null, false], ['c', '0', false], ['children', null, false], ['row', null, false]]], ['run', `log('child')`], ['destroy', `log('child gone')`]],
			body: [el('p', [], T(E('a'), '|', E('b'), '|', E('c')), ['render', 'children', [], true], ['if', 'row', [['render', 'row', [`'r'`], false]], []])]
		}, {
			name: 'Shape',
			body: [['silent', [['quiet', 'namespace="svg"']], 'svelte:options'], el('svg:rect', [attr('width', '1')])]
		}, {
			name: 'Formula',
			body: [['silent', [['quiet', 'namespace="mathml"']], 'svelte:options'], el('math:mi', [], T('x'))]
		}]
	});

test('bindable-writeback', ['ssr.bind.rerender', 'bindable.server.writeback'],
	'a child assigns the fallback value of a bindable prop to its parent, whose template is then rendered with it', {
		comps: [{
			name: 'App',
			script: [['state', 'v', 'undefined'], ['state', 'given', `'given'`], ['state', 'o', '{ k: undefined }']],
			body: [
				el('p', [attr('title', E('v'))], T(E('v'), E('given'), E('o.k'))),
				comp('Field', [['bind', 'value', 'v']]),
				comp('Field', [['bind', 'value', 'given']]),
				comp('Field', [['bind', 'value', 'o.k']]),
				['head', [el('meta', [attr('name', E('v'))])]]
			]
		}, {
			name: 'Field',
			script: [['props', [['value', `'default'`, true]]]],
			body: [el('i', [], T(E('value')))]
		}]
	});

test('special-elements', ['svelte-element.server', 'svelte-element.server.rcdata', 'svelte-element.void', 'svelte-window.server', 'svelte-document.server', 'svelte-body.server'],
	'svelte:element with element names, a void element name and falsy values; the window, document and body elements give nothing', {
		comps: [{
			name: 'App',
			script: [['state', 'name', `'section'`], ['state', 'w', 'undefined']],
			body: [
				['silent', [['on', 'keydown', 'boom'], ['quiet', 'bind:innerWidth={w}']], 'svelte:window'],
				['silent', [['on', 'click', 'boom']], 'svelte:document'],
				['silent', [['quiet', 'use:act']], 'svelte:body'],
				['dyn', `log('this', name)`, [attr('data-a', E(`log('attribute', 1)`)), ['class:', 'on', 'true']], [T('in '), ['if', 'true', [el('b', [], T('b'))], []]]],
				['dyn', `'hr'`, [attr('id', 'h')], [T('dropped')]],
				['dyn', 'null', [attr('id', E(`boom('no')`))], [T(E(`boom('no')`))]],
				['dyn', `''`, [], [T('no')]],
				['dyn', `'title'`, [], [T('a ', E(`'</title>&lt;'`))]],
				['dyn', `'x-y'`, [['quiet', 'use:act'], attr('data-b', '1')], [T(E('name'))]]
			]
		}]
	});

test('invalid-tag', ['svelte-element.server.invalid-tag'], 'a tag expression that is no element name makes the render fail', {
	comps: [{ name: 'App', script: [['props', [['t', null, false]]]], body: [T('a'), ['dyn', 't', [], [T('b')]]] }],
	props: { t: `'a b'` }
});

test('head', ['svelte-head.server', 'svelte-head.title.server', 'svelte-head.hoisted', 'ssr.output.order', 'css.injected.server'],
	'the head has the content of svelte:head in the order of rendering, then the last title, then the injected styles, each once', {
		comps: [{
			name: 'App',
			script: [['state', 't', `'<Hi>'`]],
			css: { source: 'h1 { color: red }', output: `h1.${HASH}{color:red}` },
			body: [
				el('h1', [], T(E(`log('body', t)`))),
				comp('Page', [attr('n', E('1'))]),
				comp('Page', [attr('n', E('2'))]),
				['head', [
					['title', 'first ', E(`log('title', t)`)],
					el('meta', [attr('content', E(`log('meta', t)`))]),
					['if', 'true', [['html', `'<link rel="x">'`]], []]
				]]
			]
		}, {
			name: 'Page',
			script: [['props', [['n', null, false]]]],
			css: { source: 'p { top: 0 }', output: `p.${HASH}{top:0}` },
			body: [el('p', [], T(E('n'))), ['head', [['title', 'page & ', E(`log('page', n)`)], el('meta', [attr('name', 'p', E('n'))])]]]
		}]
	});

const BOUNDARY = [
	['boundary', null, { snip: 'failed' }, [
		T('before'), comp('Broken', []), T('after'),
		['snippet', 'failed', 'e, reset', [el('b', [], T(E('e'), E('reset() ?? 0')))]]
	]],
	['boundary', { snip: 'pending' }, null, [T(E(`boom('content')`)), ['snippet', 'pending', '', [el('i', [], T('pending'))]]]],
	['boundary', { e: 'nothing' }, { e: 'nothing' }, [T('content')]],
	['boundary', null, { e: 'given' }, [['boundary', null, null, [T(E(`boom('inner')`))]]]]
];
/** @param {any[][]} body */
const broken = (body) => [
	{ name: 'App', script: [['state', 'nothing', 'null'], ['let', 'given', `raw('<s>given</s>')`]], body },
	{ name: 'Broken', script: [], body: [el('p', [], T('lost', E(`log('evaluated', '')`))), ['head', [el('meta', [attr('name', 'lost')])]], T(E(`boom('E')`))] }
];

test('boundary', ['svelte-boundary.server.pending', 'svelte-boundary.server.pending-nullish', 'svelte-boundary.server.failed'],
	'a boundary renders its pending snippet, its content, or, with transformError, its failed snippet instead of the content',
	{ comps: broken(BOUNDARY), transform: `(e) => log('transform', 'T' + e)` });

test('boundary-rethrow', ['svelte-boundary.server.default-rethrow'], 'without transformError the exception leaves the boundary', { comps: broken([BOUNDARY[0]]) });

test('boundary-no-failed', ['svelte-boundary.server.no-failed'], 'a boundary without a failed snippet does not handle the exception',
	{ comps: broken([['boundary', null, { e: 'nothing' }, [comp('Broken', [])]]]), transform: `(e) => log('transform', 'T' + e)` });

const NESTED = [
	{
		name: 'App',
		script: [['state', 'n', `'n'`]],
		body: [
			['boundary', null, { snip: 'failed' }, [
				T('outer '), ['boundary', null, { snip: 'failed' }, [
					comp('Lost', []), T(E(`boom('content')`)),
					['snippet', 'failed', 'e', [T('inner '), T(E(`boom('failed ' + e)`))]]
				]],
				['snippet', 'failed', 'e', [el('b', [], T(E('e')))]]
			]],
			['boundary', null, { snip: 'failed' }, [comp('Lost', []), T('kept'), ['snippet', 'failed', 'e', [T('no')]]]],
			['head', [['title', 'title of ', E('n')]]]
		]
	},
	{ name: 'Lost', css: { source: 'i { top: 0 }', output: `i.${HASH}{top:0}` }, body: [el('i', [], T('lost')), ['head', [['title', 'lost'], el('meta', [attr('name', 'lost')])]]] }
];

test('boundary-nested', ['svelte-boundary.server.nested', 'svelte-boundary.server.failed-throws', 'svelte-boundary.server.failed-head', 'css.injected.server'],
	'an exception of a failed snippet goes to the next boundary, and the head content and titles of the content that failed are dropped',
	{ comps: NESTED, transform: `(e) => log('transform', 'T' + e)` });

test('boundary-transform-throws', ['svelte-boundary.server.transform-throws'], 'an exception of transformError leaves every boundary',
	{ comps: broken([BOUNDARY[0]]), transform: `(e) => boom('T' + e)` });

test('content-as-text', ['ssr.output.markers', 'svelte-element.server.rcdata', 'markup.whitespace.pre-newline', 'html.textarea.server'],
	'blocks where the parser reads comments as text or drops a line feed: the additions of the implementation are not part of the text', {
		comps: [{
			name: 'App',
			script: [['state', 'yes', 'true'], ['state', 'nl', `'\\nx'`]],
			body: [
				// a block here is a known difference of the reference (sec-annex-f), see 16-special-elements/element-rcdata-block
				['dyn', `'textarea'`, [], [T('a < ', E('nl'))]],
				el('pre', [], ['if', 'yes', [T(E('nl'))], []]),
				// a value that starts with a line feed: Annex E for pre, a known difference of the reference for textarea
				el('textarea', [attr('value', '\n', E(`'x'`))]),
				el('p', [], T('a'), ['if', 'yes', [T('b')], []], T('c'), ['html', `'d'`], T('e'))
			]
		}]
	});

test('comments', ['markup.comment.removed'], 'comments are output with preserveComments only', {
	comps: [{ name: 'App', body: [el('p', [], T('a'), ['comment', 'keep 1'], T('b')), ['comment', 'keep 2'], ['if', 'true', [['comment', 'keep 3'], el('i', [])], []]] }]
}, { compile: { preserveComments: true } });

test('head-nested', ['svelte-head.server.order', 'svelte-head.title.server', 'svelte-head.hoisted'],
	'a component in the content of svelte:head, with a title of its own, and components with head content before it', {
		comps: [{
			name: 'App',
			body: [
				comp('Meta', [attr('n', '1')]),
				['head', [el('meta', [attr('name', 'a')]), ['title', E(`log('title', 'T')`)], comp('Outer', []), el('meta', [attr('name', 'b')])]],
				el('p', [], T(E(`log('body', 'x')`)))
			]
		}, {
			name: 'Outer',
			body: [el('meta', [attr('name', 'o')]), ['head', [['title', E(`log('nested title', 'N')`)]]]]
		}, {
			name: 'Meta',
			script: [['props', [['n', null, false]]]],
			body: [['head', [el('meta', [attr('name', 'm', E('n'))])]], T(E('n'))]
		}]
	});

test('script-throws', ['api.render.throw'], 'an exception of an instance script makes the render fail; the callbacks that are registered still run', {
	comps: [
		{ name: 'App', script: [['destroy', `log('gone')`]], body: [T('a'), comp('Child', [attr('p', E(`log('p', 1)`))]), T(E(`log('later')`))] },
		{ name: 'Child', script: [['run', `boom('script')`]], body: [T('b')] }
	]
});

test('async', ['async.ssr.sync-invalid', 'svelte-boundary.server.transform-promise'],
	'an awaited render has the values of await expressions; reading the result fails', {
		comps: [{
			name: 'App',
			script: [['let', 'p', 'ok(3)'], ['let', 'r', `bad('rejected')`]],
			body: [
				el('p', [attr('title', E(`await ok('t')`))], T('a', E('await p'))),
				['if', 'await ok(true)', [['each', 'await ok([1, 2])', 'x', null, null, [el('b', [], T(E('x')))], []]], []],
				comp('Child', [attr('v', E(`await ok('prop')`))]),
				['boundary', null, { snip: 'failed' }, [T('lost', E('await r')), ['snippet', 'failed', 'e', [el('i', [], T(E('e')))]]]],
				['boundary', { snip: 'pending' }, null, [T(E(`await ok('never shown')`)), ['snippet', 'pending', '', [T('pending')]]]],
				['head', [['title', E(`await ok('title')`)]]]
			]
		}, { name: 'Child', script: [['props', [['v', null, false]]]], body: [el('u', [], T(E('v'), E(`await ok('!')`)))] }],
		transform: `(e) => ok('T' + e)`
	}, { experimental: true, isolate: 'the reference leaves the context of the failed synchronous render set for the tests after this one (Annex F, sec-annex-f-ssr-context-leak)' });

test('async-pending-only', ['svelte-boundary.server.pending'], 'await expressions in a boundary with a pending snippet do not make a synchronous render fail', {
	comps: [{
		name: 'App',
		body: [T('a'), ['boundary', { snip: 'pending' }, null, [T(E(`await ok('never shown')`)), ['snippet', 'pending', '', [T('pending')]]]]]
	}]
}, { experimental: true });

test('legacy-slots', [], 'slot elements with props, fallbacks and named content', {
	comps: [{
		name: 'App', legacy: true,
		script: [['state', 's', `'s'`]],
		body: [
			['comp', 'Box', false, [attr('n', E('1'))], [T('default ', E('item'), E('s')), ['snippet', 'slot:top', '{ up }', [el('b', [], T(E('up'), E('s')))]]], '{ item }'],
			comp('Box', [])
		]
	}, {
		name: 'Box', legacy: true,
		script: [['props', [['n', '9', false]]]],
		body: [
			el('header', [], ['slot', 'top', [attr('up', E(`log('up', n + 1)`))], [T('no top ', E('n'))]]),
			el('main', [], ['slot', 'default', [attr('item', E('n'))], [el('i', [], T('fallback'))]])
		]
	}]
}, { compile: { runes: false } });

/* ---------- Writing ---------- */

/** @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name)) : [path.join(dir, e.name)])) : [];

const existing = new Set(list(OUT).map((f) => path.relative(OUT, f)));
const problems = [];
for (const [f, content] of files) {
	const file = path.join(OUT, f);
	const same = existing.delete(f) && fs.readFileSync(file, 'utf8') === content;
	if (same) continue;
	if (check) problems.push(`${f} is missing or different`);
	else {
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, content);
	}
}
for (const f of existing) {
	if (check) problems.push(`${f} is not generated`);
	else fs.unlinkSync(path.join(OUT, f));
}
if (problems.length) {
	console.error(problems.join('\n'));
	process.exit(1);
}
console.log(`${KEY}: ${files.size} files ${check ? 'are up to date' : 'written'}`);
