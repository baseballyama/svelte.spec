#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-09) for the time, the order
 * and the hosts of actions and attachments (spec/14-element-directives/01-use-directive.md,
 * 02-attach-tag.md, 05-ordering.md) from the Lean model.
 *
 * A test has several cases. A case is a page of one or more components in runes mode with actions,
 * attachments, `$effect.pre` and `$effect`; it is mounted, then variables are assigned, and at the end it is
 * unmounted. What is compared after each step is what `svelte-model directive-hosts` computes
 * (formal/lean/SvelteRender/Pkg14ElementDirectives09*.lean: `run`, the function that the theorems are about):
 * the calls in order, each with its element as it is in the document at that time (attributes, `class:` and
 * `style:` directives, content) or with the `Window`, the `Document` or the body; the `destroy` functions and
 * cleanups in order, each with the number of the call that it undoes and with whether its element is still in the document; and the DOM of the page. The
 * `random` tests have templates from a fixed pseudo-random sequence.
 *
 * The calls of a change are in the order in which their effects are created (sec-createeffect step 4.a,
 * reactivity.effect.order-update), which is not the document order when a change creates a host before a host
 * that precedes it gets a new effect. The model reports for each step whether it is (`inTreeOrder`); a page for
 * which it is not is in the test `creation-order` and not cited for use.order.tree. The abstract syntax of the inputs is what
 * the model constructs from its own parse of the source text (`svelte-model ast`).
 *
 *   node tools/lean-packages/14-element-directives-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-14-element-directives-09';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `components`: the templates; the first is the root. `pre` and `effs`: the labels of the `$effect.pre` and
 * `$effect` calls of a component. A component element passes every variable of the root to its component.
 * `vars`: the variables of the root, each an expression of JavaScript and of the tiny language of the model;
 * a function is `{fn: 'label'}`. The functions `fns.x` that the templates use are added to them. `ops`: the
 * new values of variables; an unmount follows them.
 * @typedef {{ template: string, pre?: string[], effs?: string[] }} Comp
 * @typedef {{ title: string, components: Record<string, Comp>, vars?: Record<string, string>, ops?: Array<Record<string, string>> }} Case
 */
/** @type {Array<{ name: string, spec: string[], description: string, cases: Case[] }>} */
const tests = [];

/** A page of one component. @param {string} template @param {Partial<Comp>} [rest] @returns {Record<string, Comp>} */
const one = (template, rest = {}) => ({ Main: { template, ...rest } });

const rich = (/** @type {string} */ l) => `data-n={n} class="k" class:on={c} style:color={n % 2 ? 'red' : 'blue'} use:fns.a${l} {@attach fns.b${l}}`;
const content = `text {n}{#if c}<b>yes</b>{:else}<i>no</i>{/if}{#each xs as x (x)}<u>{x}</u>{/each}<Child {n} />`;
tests.push({
	name: 'timing',
	spec: ['use.timing', 'attach.call'],
	description: 'When an action or attachment is called, its element is in the document with its attributes, directives and content, at the mount and in what a change creates',
	cases: [
		{
			title: 'regular elements',
			components: {
				Main: { template: `<div ${rich('1')}>${content}</div>{#if c}<p ${rich('2')}>${content}</p>{/if}{#each xs as x (x)}<section ${rich('3')}>{x} ${content}</section>{/each}` },
				Child: { template: `<em data-n={n}>{n}</em>` }
			},
			vars: { n: '1', c: '0', xs: '[1]' },
			ops: [{ c: '1' }, { n: '2', xs: '[2, 1, 3]' }, { c: '0' }, { n: '4', c: '1' }]
		},
		{
			title: 'svelte:element',
			components: {
				Main: { template: `<svelte:element this={tag} ${rich('1')}>${content}</svelte:element>` },
				Child: { template: `<em data-n={n}>{n}</em>` }
			},
			vars: { n: '1', c: '0', xs: '[1]', tag: `'div'` },
			ops: [{ c: '1' }, { n: '2', tag: `'p'`, xs: '[2, 1]' }, { tag: 'null' }, { n: '3', tag: `'div'` }]
		}
	]
});

/** An element with one attach tag or action. @param {string} l @param {string} [c] @param {string} [tag] */
const h = (l, c = '', tag = 'div') => `<${tag} ${l.startsWith('a') ? `use:fns.${l}` : `{@attach fns.${l}}`}>${c}</${tag}>`;
const dyn = (/** @type {string} */ l, c = '') => `<svelte:element this={tag} use:fns.a${l} {@attach fns.b${l}}>${c}</svelte:element>`;

tests.push({
	name: 'tree',
	spec: ['use.order.tree', 'use.order.element'],
	description: 'Elements inside an element before the element itself, also those of blocks and components; elements that are not nested in document order',
	cases: [
		{
			title: 'elements, blocks and components',
			components: {
				Main: {
					template:
						h('a1', h('b2') + h('a3', h('b4')) + `{#if c}${h('a5', h('b6'))}{:else}${h('b7')}{/if}` + `{#each xs as x (x)}${h('a8', `{x}${h('b9', '{x}')}`)}{/each}` + `<Child {fns} {n}>${h('a10', h('b11'))}</Child>`) +
						h('b12', `{#key n}${h('a13')}{/key}`)
				},
				Child: { template: h('b14', `{n}{@render children()}`) + h('a15') }
			},
			vars: { n: '1', c: '1', xs: '[1, 2]' },
			ops: [{ c: '0', xs: '[3, 2, 4]' }, { n: '2', c: '1' }]
		}
	]
});

tests.push({
	name: 'effects',
	spec: ['use.order.effects', 'use.order.svelte-element'],
	description: 'After every $effect.pre, after the $effects of the components inside the host element, and before the $effects of the component that contains it',
	cases: [
		{
			title: 'the components of a page',
			components: {
				Main: { pre: ['p1', 'p2'], effs: ['e1', 'e2'], template: h('a1', h('b2') + `<Child {fns} {tag}>${h('a3')}<Leaf {fns} /></Child>`) + `<Leaf {fns} />` + h('b4') },
				Child: { pre: ['p3'], effs: ['e3'], template: h('b5', `{@render children()}`) + dyn('6', '<Leaf {fns} />') },
				Leaf: { pre: ['p4'], effs: ['e4', 'e5'], template: h('a7') }
			},
			vars: { tag: `'p'` },
			ops: [{ tag: `'b'` }]
		}
	]
});

tests.push({
	name: 'svelte-element',
	spec: ['use.svelte-element', 'attach.svelte-element', 'use.order.svelte-element'],
	description: 'The host is the element of the tag; a change of the tag destroys what was applied to the old element and applies it to the new one, before the actions, attachments and $effects of the content',
	cases: [
		{
			title: 'tags',
			components: {
				Main: { effs: ['e1'], template: h('a1', dyn('2', `{n}${h('b3')}<Leaf {fns} />${dyn('4', h('a5'))}`)) + h('b6') },
				Leaf: { pre: ['p1'], effs: ['e2'], template: h('a7') }
			},
			vars: { n: '1', tag: `'div'` },
			ops: [{ tag: `'p'` }, { n: '2' }, { tag: 'null' }, { tag: 'undefined', n: '3' }, { tag: `'h1'` }, { tag: `'p'`, n: '4' }]
		},
		{
			title: 'in an if block and an each block',
			components: one(`{#if c}${dyn('1', '{n}')}{/if}{#each xs as x (x.id)}<svelte:element this={x.tag} use:x.a {@attach x.b}>{x.id}</svelte:element>{/each}`),
			vars: { n: '1', c: '1', tag: `'p'`, xs: `[{id: 1, tag: 'b', a: {fn: 'x1'}, b: {fn: 'y1'}}, {id: 2, tag: 'b', a: {fn: 'x2'}, b: {fn: 'y2'}}]` },
			ops: [
				{ tag: `'b'`, xs: `[{id: 2, tag: 'i', a: {fn: 'x2'}, b: {fn: 'y2'}}, {id: 1, tag: 'b', a: {fn: 'x1'}, b: {fn: 'y1'}}]` },
				{ c: '0', tag: `'p'` },
				{ c: '1', xs: `[{id: 1, tag: 'u', a: {fn: 'x1'}, b: {fn: 'z1'}}]` }
			]
		}
	]
});

const row = (/** @type {number} */ i) => `{id: ${i}, a: {fn: 'a${i}'}, b: {fn: 'b${i}'}, c: {fn: 'c${i}'}}`;
const rows = (/** @type {number[]} */ ...is) => `[${is.map(row).join(', ')}]`;
tests.push({
	name: 'destroy',
	spec: ['use.order.destroy', 'use.destroy', 'attach.cleanup'],
	description: 'The element leaves the document first; then the functions are called in the order of the template, whatever the times at which they were applied',
	cases: [
		{
			title: 'elements that were added and moved, and an attachment that was applied again',
			components: {
				Main: {
					effs: ['e1'],
					template: `{#if c}${h('a1', `{#if n}${h('b2')}{/if}<ul {@attach f} use:fns.a3>{#each xs as x (x.id)}<li use:x.a {@attach x.b}><svelte:element this={tag} {@attach x.c}>${h('b4')}</svelte:element></li>{/each}</ul>${dyn('5', h('a6') + '<Leaf {fns} />')}`)}{/if}`
				},
				Leaf: { effs: ['e2'], template: h('a7') }
			},
			vars: { c: '1', n: '0', tag: `'b'`, f: `{fn: 'f1'}`, xs: rows(1, 2) },
			ops: [{ xs: rows(3, 2, 1) }, { n: '1', f: `{fn: 'f2'}` }, { tag: `'i'` }, { xs: rows(2, 4, 3, 5) }, { c: '0' }, { c: '1' }, { xs: rows(5) }, { f: 'null', xs: '[]' }]
		},
		{
			title: 'an each block that removes several items after it has moved them: the order of the document, not that of their creation',
			components: one(`<ul>{#each xs as x (x)}<li use:fns.a1 {@attach fns.b2}>${h('a3', '{x}')}</li>{x}{:else}${h('a4')}{/each}</ul>{#each xs as x (x)}${h('a5', '{x}')}${dyn('6', '{x}')}{/each}`),
			vars: { xs: '[1, 2, 3, 4]', tag: `'p'` },
			ops: [{ xs: '[4, 2, 1, 3]' }, { xs: '[1]' }, { xs: '[3, 1, 2]' }, { xs: '[2, 1, 3, 4]' }, { xs: '[5]' }, { xs: '[6, 5]' }, { xs: '[]' }]
		},
		{
			title: 'the unmount',
			components: {
				Main: { effs: ['e1'], template: h('a1', `{#if n}${h('b2')}{/if}${dyn('3', h('b4') + '<Leaf {fns} />')}`) + '<Leaf {fns} />' + h('b5') },
				Leaf: { effs: ['e2', 'e3'], template: h('a6', h('b7')) }
			},
			vars: { n: '0', tag: `'p'` },
			ops: [{ n: '1' }]
		}
	]
});

const specials = (/** @type {string} */ l) =>
	['window', 'document', 'body'].map((t) => `<svelte:${t} use:fns.${t}${l} {@attach f} {@attach fns.${t}${l}x} />`).join('');
tests.push({
	name: 'special-elements',
	spec: ['use.special-elements', 'attach.special-elements'],
	description: 'Actions and attachments of svelte:window, svelte:document and svelte:body are called with the Window, the Document and the body',
	cases: [
		{
			title: 'in the root and in a component that is added',
			components: {
				Main: { effs: ['e1'], template: h('a1') + specials('1') + '{#if c}<Child {fns} {f} />{/if}' },
				Child: { template: specials('2') + h('b2') }
			},
			vars: { c: '0', f: `{fn: 'f1'}` },
			ops: [{ c: '1' }, { f: `{fn: 'f2'}` }, { c: '0' }]
		}
	]
});

// ---- random pages ------------------------------------------------------------------------------
/** @param {number} seed */
function randomCase(seed) {
	let state = (seed + 1) * 2654435761;
	const rnd = (/** @type {number} */ n) => {
		state = (Math.imul(state ^ (state >>> 15), 2246822519) + 0x9e3779b9) | 0;
		return ((state ^ (state >>> 13)) >>> 0) % n;
	};
	const pick = (/** @type {any[]} */ xs) => xs[rnd(xs.length)];
	let label = 0;
	const tags = () => {
		let out = '';
		for (let i = rnd(3) + (rnd(4) ? 0 : 1); i > 0; i--) {
			const l = `d${++label}`;
			out += pick([` use:fns.${l}`, ` {@attach fns.${l}}`, ` {@attach n % 2 ? fns.${l} : f}`, ` {@attach c && fns.${l}}`]);
		}
		return out + pick(['', ' data-n={n}', ' class:on={c}', ' style:color={c ? "red" : null}']);
	};
	/** @param {number} depth @param {string[]} comps @param {boolean} kids @returns {string} */
	const nodes = (depth, comps, kids) => Array.from({ length: 1 + rnd(3) }, () => node(depth, comps, kids)).join('');
	/** @param {number} depth @param {string[]} comps @param {boolean} kids @returns {string} */
	const node = (depth, comps, kids) => {
		if (depth === 0) return pick(['{n}', 'text', `<b${tags()}></b>`]);
		const inner = () => nodes(depth - 1, comps, kids);
		const k = rnd(12);
		if (k < 3) return `<${pick(['div', 'section'])}${tags()}>${inner()}</div>`.replace(/^<(\w+)(.*)<\/div>$/s, '<$1$2</$1>');
		if (k < 5) return `<svelte:element this={${pick(['t', 'u'])}}${tags()}>${inner()}</svelte:element>`;
		if (k < 7) return `{#if ${pick(['c', 'n % 2', '!c'])}}${inner()}${rnd(2) ? `{:else}${inner()}` : ''}{/if}`;
		if (k < 9) return `{#each xs as x (x)}<i${tags()}>{x}</i>${rnd(2) ? inner() : ''}{/each}`;
		if (k < 10) return `{#key n}${inner()}{/key}`;
		if (kids && k < 11) return '{@render children()}';
		return comps.length ? `<${comps[rnd(comps.length)]}>${inner()}</X>`.replace(/^<(\w+)>(.*)<\/X>$/s, '<$1 {fns} {n} {c} {t} {u} {f} {xs}>$2</$1>') : node(depth - 1, comps, kids);
	};
	const values = /** @type {Record<string, () => string>} */ ({
		n: () => String(rnd(4)),
		c: () => String(rnd(2)),
		t: () => pick([`'p'`, `'h1'`, `'h2'`, 'null']),
		u: () => pick([`'u'`, `'s'`]),
		f: () => pick([`{fn: 'f1'}`, `{fn: 'f2'}`, 'null']),
		xs: () => {
			const xs = [1, 2, 3, 4, 5, 6];
			return `[${Array.from({ length: rnd(6) }, () => xs.splice(rnd(xs.length), 1)[0]).join(', ')}]`;
		}
	});
	return /** @type {Case} */ ({
		title: `page ${seed}`,
		components: {
			Main: { pre: ['p1'], effs: ['e1'], template: nodes(3, ['A', 'B'], false) },
			A: { pre: ['p2'], effs: ['e2', 'e3'], template: nodes(2, ['B'], true) },
			B: { effs: ['e4'], template: nodes(1, [], true) }
		},
		vars: Object.fromEntries(Object.entries(values).map(([k, v]) => [k, v()])),
		ops: Array.from({ length: 4 }, () => Object.fromEntries(Object.entries(values).flatMap(([k, v]) => (rnd(3) ? [] : [[k, v()]]))))
	});
}

// ---- the sources -------------------------------------------------------------------------------
/** The functions `fns.x` of a case. @param {Case} c */
const functions = (c) => [...new Set(Object.values(c.components).flatMap(({ template }) => [...template.matchAll(/\bfns\.(\w+)/g)].map((m) => m[1])))];
/** @param {Case} c @returns {Record<string, string>} */
const variables = (c) => ({ ...c.vars, fns: `{${functions(c).map((l) => `${l}: {fn: '${l}'}`).join(', ')}}` });

/** @param {Case} c @param {string} name */
function sourceOf(c, name) {
	const { template, pre = [], effs = [] } = c.components[name];
	const root = Object.keys(c.components)[0] === name;
	const vars = variables(c);
	const used = Object.keys(c.components).filter((n) => template.includes(`<${n}`));
	const script = [
		`import { ${root ? 'build, ' : ''}callback } from '../lib.js';`,
		...used.map((n) => `import ${n} from './${n}.svelte';`),
		...(root
			? Object.entries(vars).map(([n, v]) => (c.ops?.some((o) => n in o) ? `let ${n} = $state.raw(build(${v}));` : `const ${n} = build(${v});`))
			: [`let { ${[...Object.keys(vars), 'children'].filter((n) => new RegExp(`\\b${n}\\b`).test(template)).join(', ')} } = $props();`]),
		...pre.map((l) => `$effect.pre(callback('pre ${l}'));`),
		...effs.map((l) => `$effect(callback('${l}()', '~${l}'));`),
		...(root && c.ops?.length
			? ['const ops = [', ...c.ops.map((o) => `\t() => { ${Object.entries(o).map(([n, v]) => `${n} = build(${v});`).join(' ')} },`), '];', 'export function op(k) {', '\tops[k]();', '}']
			: [])
	];
	return `<svelte:options runes />\n<script>\n${script.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${template}\n`;
}

const LIB = `// Generated by tools/lean-packages/14-element-directives-09.js. Do not edit: regenerate.
/** What happened since the last step. @type {string[]} */
let lines = [];
/** The number of calls of actions, attachments and \`$effect\` callbacks. */
let calls = 0;
/** The functions by their labels. @type {Map<string, Function>} */
let functions = new Map();

/** The canonical DOM of nodes, as the model writes it. @param {Iterable<Node>} nodes @returns {string} */
export function canon(nodes) {
	return Array.from(nodes, (node) => {
		if (node instanceof Text) return node.data;
		if (!(node instanceof Element)) return '';
		const attributes = new Map(Array.from(node.attributes, (a) => [a.name, a.value]));
		if (attributes.has('class')) attributes.set('class', Array.from(node.classList).sort().join(' '));
		const { style } = /** @type {HTMLElement} */ (node);
		if (attributes.has('style')) attributes.set('style', Array.from(style, (p) => \`\${p}:\${style.getPropertyValue(p)}\`).sort().join(';'));
		for (const name of ['class', 'style']) if (attributes.get(name) === '') attributes.delete(name); // whether it stays is implementation-defined
		const start = [...attributes].sort(([a], [b]) => (a < b ? -1 : 1)).map(([n, v]) => \` \${n}="\${v}"\`);
		return \`<\${node.localName}\${start.join('')}>\${canon(node.childNodes)}</\${node.localName}>\`;
	}).join('');
}

/** The argument of a call. @param {any} host */
const show = (host) =>
	host === window ? 'window' : host === document ? 'document' : host === document.body ? 'body' : canon([host]) + (host.isConnected ? '' : ' out');

/** A function that is an action and an attachment. @param {string} label */
function create(label) {
	return (/** @type {any} */ host) => {
		const call = ++calls;
		lines.push(\`\${label}(\${show(host)})\`);
		const undo = () => {
			lines.push(\`~\${label} #\${call}\${host instanceof Element && host !== document.body && host.isConnected ? ' in' : ''}\`);
		};
		return Object.assign(undo, { destroy: undo });
	};
}

/** The value that a description describes: \`{fn}\` is a function, the same one for the same label. @param {any} v @returns {any} */
export function build(v) {
	if (v === null || typeof v !== 'object') return v;
	if (Array.isArray(v)) return v.map(build);
	if (v.fn === undefined) return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, build(x)]));
	if (!functions.has(v.fn)) functions.set(v.fn, create(v.fn));
	return functions.get(v.fn);
}

/** The callback of an effect. @param {string} line @param {string} [undo] */
export const callback = (line, undo) => () => {
	lines.push(line);
	if (!undo) return;
	const call = ++calls;
	return () => void lines.push(\`\${undo} #\${call}\`);
};

export function reset() {
	[lines, calls, functions] = [[], 0, new Map()];
}
export function take() {
	const result = lines;
	lines = [];
	return result;
}
`;

// ---- the expected values -----------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** What the model computes for pages. @param {Case[]} cases @returns {Promise<any[]>} */
async function model(cases) {
	const texts = cases.flatMap((c) => Object.keys(c.components).map((name) => sourceOf(c, name)));
	const parsed = await runAst(
		texts.map((text) => astItem(text, { fragments: convert(text, { runes: true }).syntax.fragments })),
		{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
	);
	let next = 0;
	const input = cases.map((c) => ({
		components: Object.entries(c.components).map(([name, { pre = [], effs = [] }]) => {
			const r = parsed[next++];
			if (!r.ok) throw new Error(`${c.title}: the model rejects the source text of ${name}: ${JSON.stringify(r.error)}`);
			return { name, pre, effs, component: r.component };
		}),
		vars: Object.entries(variables(c)),
		ops: [...(c.ops ?? []).map((o) => ({ set: Object.entries(o) })), { unmount: true }]
	}));
	return JSON.parse(execFileSync(BIN, ['directive-hosts'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
}

const candidates = Array.from({ length: 40 }, (_, seed) => randomCase(seed));
const computed = await model(candidates);
const inOrder = (/** @type {any} */ out) => out.steps.every((/** @type {any} */ s) => s.inTreeOrder);
const pages = candidates.filter((_, i) => inOrder(computed[i])).slice(0, 12);
const others = candidates.filter((_, i) => !inOrder(computed[i])).slice(0, 4);
if (pages.length < 12 || others.length < 4) throw new Error('too few random pages');
for (let i = 0; i < 3; i++) {
	tests.push({
		name: `random-${i}`,
		spec: ['use.order.tree', 'use.order.effects', 'use.order.svelte-element', 'use.order.destroy', 'use.timing'],
		description: 'Pages with nested elements, svelte:element, blocks and components',
		cases: pages.slice(4 * i, 4 * i + 4)
	});
}
tests.push({
	name: 'creation-order',
	spec: ['reactivity.effect.order-update', 'use.order.effects', 'use.order.svelte-element', 'use.order.destroy', 'use.timing'],
	description: 'In a change, the calls for elements that are not nested are in the order in which their effects are created, which can be another one than the document order',
	cases: [
		{
			title: 'a new item, and another attachment for the item before it',
			components: one('{#each xs as x (x)}<i {@attach f}>{x}</i>{/each}'),
			vars: { xs: '[1]', f: `{fn: 'f1'}` },
			ops: [{ xs: '[1, 2]', f: `{fn: 'f2'}` }]
		},
		{
			title: 'a new item, and a new element in the item before it',
			components: one('{#each xs as x (x)}<div>{#if c}<i use:fns.a>{x}</i>{/if}</div>{/each}'),
			vars: { xs: '[1]', c: '0' },
			ops: [{ xs: '[1, 2]', c: '1' }]
		},
		{
			title: 'an item that goes, and an element in the item before it that goes: two branches, the outer one first',
			components: one('{#each xs as x (x)}<div use:fns.a>{#if c}<i use:fns.b>{x}</i>{/if}</div>{/each}'),
			vars: { xs: '[1, 2]', c: '1' },
			ops: [{ xs: '[1]', c: '0' }]
		},
		...others
	]
});
const all = tests.flatMap((t) => t.cases.map((c, i) => ({ t, c, dir: `page${i}` })));
const outs = await model(all.map(({ c }) => c));
for (const [i, { t, c }] of all.entries()) {
	if (outs[i].error) throw new Error(`${t.name}, ${c.title}: ${outs[i].error}`);
	if (t.name !== 'creation-order' && !inOrder(outs[i])) throw new Error(`${t.name}, ${c.title}: the calls are not in document order`);
}

for (const t of tests) {
	const cases = all.map((x, k) => ({ ...x, out: outs[k] })).filter((x) => x.t === t);
	const table = cases.map(({ c, out }) => {
		const names = ['mount', ...(c.ops ?? []).map((o) => Object.entries(o).map(([n, v]) => `${n} = ${v}`).join(', ') || 'nothing'), 'unmount'];
		const steps = out.steps.map((/** @type {any} */ s, /** @type {number} */ i) => {
			const lines = s.lines.map((/** @type {string} */ l) => `\t\t\t\t\t${JSON.stringify(l)}`).join(',\n');
			return `\t\t\t[\n\t\t\t\t${JSON.stringify(names[i])},\n\t\t\t\t[${lines ? `\n${lines}\n\t\t\t\t` : ''}],\n\t\t\t\t${JSON.stringify(s.html)}\n\t\t\t]`;
		});
		return `\t{\n\t\ttitle: ${JSON.stringify(c.title)},\n\t\tsteps: [\n${steps.join(',\n')}\n\t\t]\n\t}`;
	});
	for (const x of cases) for (const name of Object.keys(x.c.components)) files.set(`${t.name}/${x.dir}/${name}.svelte`, sourceOf(x.c, name));
	files.set(`${t.name}/lib.js`, LIB);
	files.set(
		`${t.name}/main.svelte.js`,
		`// Generated by tools/lean-packages/14-element-directives-09.js. Do not edit: regenerate.\n${cases.map((x, i) => `import C${i} from './${x.dir}/Main.svelte';`).join('\n')}\n\nexport const components = [${cases.map((_, i) => `C${i}`).join(', ')}];\nexport { mount, unmount } from 'svelte';\nexport * from './lib.js';\n`
	);
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/14-element-directives-09.js from the Lean model
// (formal/lean/SvelteRender, Annex D, \`directive-hosts\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * For each page: the mount, the changes and the unmount, each with what it calls and the DOM after it.
 * \`l(element)\` is a call of the action or attachment \`l\`, \`l()\` and \`pre l\` are callbacks of \`$effect\` and
 * \`$effect.pre\`, and \`~l #k\` is the teardown for the k-th call of an action,
 * attachment or \`$effect\` (\`in\`: its element is still in the document).
 * @type {Array<{ title: string, steps: Array<[string, string[], string]> }>}
 */
const cases = [
${table.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	async test({ module: m, assert, flushSync }) {
		for (const [i, { title, steps }] of cases.entries()) {
			m.reset();
			const target = document.body.appendChild(document.createElement('main'));
			/** @type {any} */
			let instance;
			for (const [k, [name, lines, html]] of steps.entries()) {
				if (k === 0) instance = m.mount(m.components[i], { target });
				else if (name === 'unmount') await m.unmount(instance);
				else instance.op(k - 1);
				flushSync();
				const step = \`\${title}, step \${k}: \${name}\`;
				assert.deepEqual(m.take(), lines, step);
				assert.equal(m.canon(target.childNodes), html, \`DOM after \${step}\`);
			}
			target.remove();
		}
	}
});
`
	);
}

// ---- the files ---------------------------------------------------------------------------------
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${tests.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: ${tests.length} tests`);
}
