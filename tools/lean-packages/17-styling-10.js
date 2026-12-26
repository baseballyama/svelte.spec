#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-10) for component scopes and for how
 * style sheets reach the document (sec-css-output) from the Lean model of styling (formal/lean/SvelteStyle,
 * `svelte-model css-inject`, which runs the definitions that the theorems of Pkg17Styling10*.lean are about).
 *
 * A test runs programs. A program works on a page with two documents, two shadow trees (one in the other),
 * elements that are not connected and DocumentFragments, mounts components into them, moves elements, destroys
 * instances, and runs the effects. After each flush it compares, with what the model says:
 *
 * - the number of `style` elements among the children of each node of the page;
 * - for every element that a component created, which of the tracked properties the rules give it: by
 *   `getComputedStyle` in the global document, and elsewhere with the style sheets of the root of the element
 *   and a copy of its tree in a temporary shadow tree (jsdom has no CSSOM in documents without a browsing context).
 *
 * A.svelte and B.svelte are the same text, as are E.svelte and F.svelte: only their `filename` is different.
 *
 * G.svelte is compiled as a custom element with css: "external" (without a tag, so that it is only mounted), and H.svelte
 * passes its own elements as children to A and E, whose rules must not match them.
 *
 * The test `page` renders the pairs of these inside each other on the server and on the client and hydrates the result.
 *
 * Not generated, because the reference fails (reported by the package): a target whose root has a property `host` for another
 * reason than being a ShadowRoot (an `<a href>` that is not connected, a document with `<form name="host">`), and
 * two `filename` options for which the hash of the reference is the same.
 *
 *   node tools/lean-packages/17-styling-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-10');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- components ---------------------------------------------------------------------------------

/** @typedef {any} Out an element or an instance that a component creates (`SvelteStyle.Pkg17Styling10.Out`) */
const el = (/** @type {number} */ elem, /** @type {string} */ tag, /** @type {Out[]} */ kids = []) => ({ el: { tag, attrs: [], elem, kids } });
const node = (/** @type {number} */ id, /** @type {string} */ tag, /** @type {any[]} */ kids = ['text']) => ({ el: { id, tag, attrs: [], kids } });

/** The style sheet of A, B, E and F. `div p` applies only if the `div` and the `p` are of the same component. */
const PAIR = `
	@keyframes k { from { opacity: 0; } }
	p { order: 1; animation-name: k; }
	div p { z-index: 1; }
`;
const PAIR_TEXT = `<script>
	let { children } = $props();
</script>

{#if children}<div>{@render children()}</div>{/if}<p>t</p>

<style>${PAIR}</style>
`;
const PAIR_TEMPLATE = [{ cond: { frags: [[node(0, 'div', [{ cond: { frags: [null], pick: 0 } }])], null], pick: 0 } }, node(1, 'p')];
const INJECTED = '<svelte:options css="injected" />\n\n';

/** The components by number: file name, options, style sheet, template for the analysis, and the text of the file. */
const COMPONENTS = [
	{ file: 'A.svelte', injected: true, content: PAIR, template: PAIR_TEMPLATE, text: INJECTED + PAIR_TEXT },
	{ file: 'B.svelte', injected: true, content: PAIR, template: PAIR_TEMPLATE, text: INJECTED + PAIR_TEXT },
	{ file: 'C.svelte', injected: true, content: ' p { flex-grow: 1; } ', template: [node(0, 'p')], text: `${INJECTED}<p>c</p>\n\n<style> p { flex-grow: 1; } </style>\n` },
	{ file: 'E.svelte', injected: false, content: PAIR, template: PAIR_TEMPLATE, text: PAIR_TEXT },
	{ file: 'F.svelte', injected: false, content: PAIR, template: PAIR_TEMPLATE, text: PAIR_TEXT },
	{
		file: 'N.svelte',
		injected: true,
		content: ' section { column-count: 2; } ',
		template: [node(0, 'section', [{ comp: { kids: [{ comp: { kids: [] } }] } }, { comp: { kids: [] } }, { comp: { kids: [{ comp: { kids: [] } }] } }])],
		text: `${INJECTED}<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import E from './E.svelte';
	import F from './F.svelte';
</script>

<section><A><B /></A><C /><E><F /></E></section>

<style> section { column-count: 2; } </style>
`
	},
	{
		file: 'T.svelte',
		injected: false,
		content: ' section { column-count: 2; } ',
		template: [node(0, 'section', [{ cond: { frags: [[{ comp: { kids: [] } }], null], pick: 0 } }])],
		text: `<script>
	import C from './C.svelte';
	let { toggle } = $props();
	let on = $state(false);
	toggle(() => (on = !on));
</script>

<section>{#if on}<C />{/if}</section>

<style> section { column-count: 2; } </style>
`
	},
	{
		file: 'G.svelte',
		injected: false,
		customElement: true,
		content: ' p { flex-grow: 1; } ',
		template: [node(0, 'p')],
		text: `<svelte:options customElement={{ shadow: 'open' }} />\n\n<p>g</p>\n\n<style> p { flex-grow: 1; } </style>\n`
	},
	{
		file: 'H.svelte',
		injected: true,
		content: PAIR,
		template: [{ comp: { kids: [node(0, 'p')] } }, { comp: { kids: [node(1, 'p')] } }],
		text: `${INJECTED}<script>
	import A from './A.svelte';
	import E from './E.svelte';
</script>

<A><p>h</p></A><E><p>h</p></E>

<style>${PAIR}</style>
`
	}
];
const [A, B, C, E, F, N, T, G, H] = COMPONENTS.map((_, k) => k);
/** The tracked properties, none of them inherited, with the values that the rules give them. */
const PROPS = { order: '1', 'z-index': '1', 'flex-grow': '1', 'column-count': '2' };

/** An instance with what it creates. @param {number} c @param {Out[]} [children] @returns {{ comp: number, body: Out[] }} */
function inst(c, children) {
	const of = (/** @type {number} */ k, /** @type {Out[]} */ ...kids) => ({ inst: inst(k, kids.length ? kids : undefined) });
	switch (c) {
		case C:
		case G:
			return { comp: c, body: [el(0, 'p')] };
		case N:
			return { comp: c, body: [el(0, 'section', [of(A, of(B)), of(C), of(E, of(F))])] };
		case T:
			return { comp: c, body: [el(0, 'section')] };
		case H:
			return { comp: c, body: [A, E].map((x, k) => ({ inst: inst(x, [{ snip: { comp: H, body: [el(k, 'p')] } }]) })) };
		default:
			return { comp: c, body: [...(children ? [el(0, 'div', children)] : []), el(1, 'p')] };
	}
}
// ---- the page -----------------------------------------------------------------------------------

/** The nodes of the page of each program before anything is mounted (`makePage` of the tests creates the same ones). */
const PAGE = [
	{ kind: 'doc' },
	{ kind: 'head', parent: 0 },
	{ kind: 'el', tag: 'body', parent: 0 },
	{ kind: 'el', parent: 2 },
	{ kind: 'doc', doc: 4 },
	{ kind: 'head', parent: 4, doc: 4 },
	{ kind: 'el', tag: 'body', parent: 4, doc: 4 },
	{ kind: 'el' },
	{ kind: 'shadow', host: 16 },
	{ kind: 'el', parent: 8 },
	{ kind: 'shadow', host: 9 },
	{ kind: 'frag' },
	{ kind: 'el', doc: 4 },
	{ kind: 'frag', doc: 4 },
	{ kind: 'el', parent: 12, doc: 4 },
	{ kind: 'el', parent: 2 },
	{ kind: 'el', parent: 2 }
].map((n) => ({ tag: 'div', parent: null, doc: 0, host: 0, ...n }));
const [PLAIN, BODY1, DETACHED, SHADOW, IN_SHADOW, SHADOW2, FRAGMENT, DETACHED1, FRAGMENT1, IN_DETACHED1, MAIN] = [3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

// ---- programs -----------------------------------------------------------------------------------

/**
 * An operation of a program: mount the component into the node; destroy the `k`-th mount; append an element to a node; remove
 * an element; run the effects; show or hide the block of the first mount, which is an instance of T, and run the effects.
 * @typedef {['mount', number, number] | ['unmount', number] | ['move', number, number] | ['remove', number] | ['flush'] | ['toggle']} POp
 */

/** The operations of the model for a program, and the index of the state after each flush. @param {POp[]} program */
function modelOps(program) {
	/** @type {any[]} */
	const ops = [];
	/** @type {number[]} */
	const flushes = [];
	/** the numbers of the mounts of the program among those of the model @type {number[]} */
	const mounts = [];
	let count = 0;
	/** @type {number | null} */
	let shown = null;
	const mount = (/** @type {number} */ t, /** @type {number} */ c) => {
		const i = inst(c);
		ops.push({ mount: { t, c, body: i.body } });
		return count++;
	};
	for (const op of program) {
		if (op[0] === 'mount') mounts.push(mount(op[1], op[2]));
		else if (op[0] === 'unmount') ops.push({ destroy: { m: mounts[op[1]] } });
		else if (op[0] === 'move') ops.push({ move: { i: op[1], p: op[2] } });
		else if (op[0] === 'remove') ops.push({ remove: { i: op[1] } });
		else if (op[0] === 'toggle') {
			if (shown === null) {
				// the nodes of the instance of T: the place of the instance, then the `section`
				shown = mount(PAGE.length + 1, C);
			} else {
				ops.push({ destroy: { m: shown } });
				shown = null;
			}
		}
		if (op[0] === 'flush' || op[0] === 'toggle') {
			ops.push('flush');
			flushes.push(ops.length);
		}
	}
	return { ops, flushes };
}

/** @typedef {{ name: string, spec: string[], description: string, programs: POp[][] }} Case */
/** @type {Case[]} */
const cases = [
	{
		name: 'mount-document',
		spec: ['css.injected.client', 'css.output.external'],
		description: 'Components mounted into the document: the head gets the style sheet of each injected component that has an instance, also inside another one, and its rules apply; none of an external one',
		programs: [
			[['mount', MAIN, N], ['flush'], ['mount', PLAIN, C], ['flush']],
			[['mount', MAIN, C], ['flush'], ['mount', MAIN, E], ['flush'], ['mount', PLAIN, A], ['flush']],
			// a component compiled as a custom element; elements that a component passes to others as children
			[['mount', MAIN, G], ['flush'], ['mount', PLAIN, C], ['flush']],
			[['mount', MAIN, H], ['flush'], ['mount', PLAIN, B], ['flush']],
			// the effects of several mounts wait at the same time, with other mounts, moves and destructions between
			[['mount', MAIN, A], ['mount', SHADOW, G], ['move', PLAIN, SHADOW], ['mount', PLAIN, H], ['unmount', 1], ['mount', BODY1, C], ['flush']]
		]
	},
	{
		name: 'per-component',
		spec: ['css.injected.per-component', 'css.injected.client'],
		description: 'Each injected component adds its own style sheet, also when the texts of two of them are the same',
		programs: [
			[['mount', MAIN, A], ['mount', MAIN, B], ['flush'], ['mount', MAIN, C], ['mount', MAIN, A], ['flush']],
			[['mount', SHADOW, B], ['flush'], ['mount', SHADOW, A], ['mount', MAIN, A], ['flush']]
		]
	},
	{
		name: 'persist',
		spec: ['css.injected.persist'],
		description: 'Style elements stay when the instances are destroyed by unmount() or by a block, or removed with the element that they are in, and still apply to later instances',
		programs: [
			[['mount', MAIN, T], ['flush'], ['toggle'], ['toggle'], ['toggle'], ['unmount', 0], ['flush'], ['mount', PLAIN, C], ['flush']],
			[['mount', MAIN, N], ['mount', SHADOW, A], ['mount', BODY1, C], ['flush'], ['unmount', 0], ['unmount', 1], ['unmount', 2], ['flush'], ['mount', SHADOW, A], ['mount', MAIN, C], ['flush']],
			[['mount', PLAIN, C], ['mount', IN_SHADOW, B], ['flush'], ['remove', PLAIN], ['remove', IN_SHADOW], ['flush'], ['unmount', 0], ['flush']],
			[['mount', MAIN, G], ['mount', SHADOW, H], ['flush'], ['unmount', 0], ['unmount', 1], ['flush'], ['mount', MAIN, G], ['flush']]
		]
	},
	{
		name: 'shadow-root',
		spec: ['css.injected.shadow-root'],
		description: 'In a shadow tree, the innermost shadow root around the target gets the style sheets and the head none, also when the target is the shadow root itself, and they apply in this tree only',
		programs: [
			[['mount', SHADOW, A], ['flush'], ['mount', MAIN, A], ['flush']],
			[['mount', IN_SHADOW, N], ['flush']],
			[['mount', SHADOW2, C], ['flush'], ['mount', IN_SHADOW, C], ['mount', IN_SHADOW, B], ['flush']],
			[['mount', IN_SHADOW, G], ['mount', SHADOW, H], ['flush']]
		]
	},
	{
		name: 'detached',
		spec: ['css.injected.detached'],
		description: 'For a target in an element that is not connected or in a DocumentFragment, the head of its node document gets the style sheets',
		programs: [
			[['mount', DETACHED, N], ['flush'], ['move', DETACHED, MAIN], ['flush']],
			[['mount', FRAGMENT, C], ['flush']],
			[['mount', IN_DETACHED1, A], ['flush']],
			[['mount', FRAGMENT1, C], ['mount', DETACHED1, B], ['flush'], ['move', DETACHED1, BODY1], ['flush']]
		]
	},
	{
		name: 'other-document',
		spec: ['css.injected.other-document'],
		description: 'For a target in another document, the head of that document gets the style sheets and the head of the global document none',
		programs: [
			[['mount', BODY1, N], ['flush'], ['mount', MAIN, C], ['flush']],
			[['mount', MAIN, C], ['flush'], ['mount', BODY1, C], ['flush']],
			[['mount', BODY1, H], ['mount', BODY1, G], ['flush']]
		]
	},
	{
		name: 'at-flush',
		spec: ['css.injected.client', 'css.injected.shadow-root', 'css.injected.detached', 'css.injected.other-document'],
		description: 'The target is chosen when the first effects run: an element that moved after mount() counts where it is then; an instance destroyed before adds nothing',
		programs: [
			[['mount', DETACHED, C], ['move', DETACHED, SHADOW], ['flush']],
			[['mount', DETACHED, A], ['move', DETACHED, BODY1], ['flush']],
			[['mount', PLAIN, C], ['move', PLAIN, BODY1], ['remove', PLAIN], ['flush']],
			[['mount', IN_DETACHED1, C], ['move', IN_DETACHED1, MAIN], ['flush']],
			[['mount', MAIN, C], ['mount', MAIN, B], ['unmount', 0], ['flush']]
		]
	},
	{
		name: 'external',
		spec: ['css.output.external'],
		description: 'Components compiled with css: "external" add no style element to any tree; the returned CSS, which is in the document, applies to their elements there and nowhere else',
		programs: [
			[['mount', MAIN, E], ['mount', PLAIN, F], ['mount', SHADOW, E], ['mount', BODY1, F], ['mount', DETACHED, E], ['flush'], ['unmount', 0], ['move', DETACHED, MAIN], ['flush']],
			[['mount', MAIN, T], ['flush'], ['mount', MAIN, F], ['flush']]
		]
	}
];

// ---- random programs: mulberry32 ------------------------------------------------------------------
let seed = 171000;
function rand() {
	seed = (seed + 0x6d2b79f5) >>> 0;
	let t = seed;
	t = Math.imul(t ^ (t >>> 15), t | 1);
	t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
	return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
/** @template T @param {T[]} xs @returns {T} */
const pick = (xs) => xs[Math.floor(rand() * xs.length)];
{
	const targets = [PLAIN, BODY1, DETACHED, SHADOW, IN_SHADOW, SHADOW2, FRAGMENT, DETACHED1, FRAGMENT1, IN_DETACHED1, MAIN];
	const elements = [PLAIN, DETACHED, IN_SHADOW, DETACHED1, IN_DETACHED1, 16];
	const programs = Array.from({ length: 40 }, () => {
		/** @type {POp[]} */
		const program = [];
		let live = 0;
		const alive = new Set();
		for (let k = 0; k < 9; k++) {
			const x = rand();
			if (x < 0.4 || live === 0) {
				program.push(['mount', pick(targets), pick([A, A, B, C, C, E, N, G, H])]);
				alive.add(live++);
			} else if (x < 0.5 && alive.size) {
				const m = pick([...alive]);
				alive.delete(m);
				program.push(['unmount', m]);
			} else if (x < 0.75) program.push(['move', pick(elements), pick(targets)]);
			else if (x < 0.82) program.push(['remove', pick(elements)]);
			else program.push(['flush']);
		}
		program.push(['flush']);
		return program;
	});
	cases.push({
		name: 'random',
		spec: ['css.injected.client', 'css.injected.once', 'css.injected.per-component', 'css.injected.persist', 'css.injected.shadow-root', 'css.injected.detached', 'css.injected.other-document', 'css.output.external'],
		description: 'Random programs: mounts into documents, shadow trees and trees that are in neither, destroyed instances, moved and removed elements',
		programs
	});
}

// ---- the model ----------------------------------------------------------------------------------

const components = COMPONENTS.map((c) => ({ filename: c.file, cssHash: null, injected: c.injected, customElement: c.customElement ?? false, content: c.content, template: c.template }));
/** @param {any[]} inputs @returns {any[]} */
const model = (inputs) => JSON.parse(execFileSync(BIN, ['css-inject'], { input: JSON.stringify(inputs.map((x) => ({ server: null, ...x }))), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** What a state says: the number of style elements of each node of the page, and the tracked properties of each element of a component. @param {any} state */
function expectation(state) {
	const styles = PAGE.map((_, u) => state.styles.find((/** @type {any} */ x) => x[0] === u)?.[1].length ?? 0);
	if (state.styles.some((/** @type {any} */ x) => x[0] >= PAGE.length)) throw new Error('a style element in a node of a component');
	return { styles, props: state.elements.map((/** @type {any} */ e) => Object.keys(PROPS).filter((p) => e.props.includes(p)).join(' ')) };
}

/** @type {Map<string, string>} */
const files = new Map();
const HEADER = `// Generated by tools/lean-packages/17-styling-10.js from the Lean model of styling
// (formal/lean/SvelteStyle/Pkg17Styling10*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
/** The rules of the tracked properties as text of a test. */
const TRACKED = `/** The tracked properties and the values that the rules give them. @type {Record<string, string>} */
const tracked = ${JSON.stringify(PROPS)};
`;
const addComponents = (/** @type {string} */ name) => COMPONENTS.forEach((c) => files.set(`${name}/${c.file}`, c.text));

for (const c of cases) {
	const translated = c.programs.map(modelOps);
	const outs = model(translated.map(({ ops }) => ({ components, nodes: PAGE, external: true, ops })));
	const programs = c.programs.map((ops, k) => {
		if (!outs[k].free || !outs[k].valid) throw new Error(`${c.name}: outside the hypotheses of the theorems`);
		return { ops, expected: translated[k].flushes.map((f) => expectation(outs[k].states[f])) };
	});
	addComponents(c.name);
	files.set(
		`${c.name}/main.svelte`,
		`<script>
	import { mount, unmount } from 'svelte';
${COMPONENTS.map((x) => `	import ${x.file[0]} from './${x.file}';`).join('\n')}

	export const api = { mount, unmount, components: [${COMPONENTS.map((x) => x.file[0]).join(', ')}] };
</script>
`
	);
	files.set(
		`${c.name}/test.js`,
		`${HEADER}
/**
 * Each program with what is expected after each flush: the number of style elements among the children of each node of the page
 * (\`makePage\`), and for each element that a component created, in order, the tracked properties that rules give it.
 * Operations: mount the component into the node; unmount a mount; append an element to a node; remove an element; run the
 * effects; toggle the block of the first mount and run the effects.
 * @type {Array<{ ops: any[][], expected: Array<{ styles: number[], props: string[] }> }>}
 */
const programs = [
${programs.map((p) => `\t${JSON.stringify(p)}`).join(',\n')}
];
${TRACKED}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (no server or hydrate mode: the test mounts the components itself)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, window, document, flushSync, instance }) {
		const { mount, unmount, components } = /** @type {any} */ (instance).api;
		/** the style element of the harness with the external CSS */
		const own = new Set(document.head.querySelectorAll('style'));

		/** @returns {any[]} */
		function makePage() {
			for (const s of document.head.querySelectorAll('style')) if (!own.has(s)) s.remove();
			const div = (/** @type {Document} */ d) => d.createElement('div');
			const plain = document.body.appendChild(div(document));
			const host = document.body.appendChild(div(document));
			const other = document.implementation.createHTMLDocument('other');
			const shadow = host.attachShadow({ mode: 'open' });
			const inner = shadow.appendChild(div(document));
			const outer1 = div(other);
			const inner1 = outer1.appendChild(div(other));
			return [
				document, document.head, document.body, plain, other, other.head, other.body, div(document), shadow, inner,
				inner.attachShadow({ mode: 'open' }), document.createDocumentFragment(), outer1, other.createDocumentFragment(), inner1, target, host
			];
		}

		/** The tracked properties that rules give the elements. @param {any[]} els */
		function propsOf(els) {
			const read = (/** @type {Element} */ el) => {
				const style = window.getComputedStyle(el);
				return Object.keys(tracked).filter((p) => style.getPropertyValue(p) === tracked[p]).join(' ');
			};
			/** @type {Map<any, string>} */
			const found = new Map();
			// an element inside a shadow host, which no slot shows, has no computed style of its own
			const shown = (/** @type {any} */ el) => {
				for (let n = el; n; n = n.parentElement) if (n.shadowRoot) return false;
				return el.getRootNode() === document;
			};
			for (const el of els) if (shown(el)) found.set(el, read(el));
			const rest = els.filter((el) => !found.has(el));
			for (const root of new Set(rest.map((el) => el.getRootNode()))) {
				const here = rest.filter((el) => el.getRootNode() === root);
				if (!root.head && !root.host) for (const el of here) found.set(el, '');
				else {
					// the style sheets of the tree and a copy of it, in a shadow tree of the global document
					const host = document.body.appendChild(document.createElement('div'));
					const copy = host.attachShadow({ mode: 'open' });
					const nodes = [...(root.head ? [root.body] : root.children)].filter((n) => n.localName !== 'style');
					for (const s of (root.head ?? root).children) if (s.localName === 'style') copy.append(document.importNode(s, true));
					for (const n of nodes) {
						const m = copy.appendChild(document.importNode(n, true));
						const copies = [m, ...m.querySelectorAll('*')];
						[n, ...n.querySelectorAll('*')].forEach((el, i) => {
							if (here.includes(el)) found.set(el, read(copies[i]));
						});
					}
					host.remove();
				}
			}
			return els.map((el) => found.get(el));
		}

		programs.forEach(({ ops, expected }, k) => {
			const page = makePage();
			/** @type {any[]} */
			const mounts = [];
			/** @type {any[]} */
			const els = [];
			/** @type {any} */
			let toggle;
			const collect = (/** @type {any} */ node) => {
				for (const el of node.querySelectorAll('*')) if (el.localName !== 'style' && !page.includes(el) && !els.includes(el)) els.push(el);
			};
			let at = 0;
			ops.forEach((op, i) => {
				if (op[0] === 'mount') {
					mounts.push(mount(components[op[2]], { target: page[op[1]], props: { toggle: (/** @type {any} */ f) => (toggle = f) } }));
					collect(page[op[1]]);
				} else if (op[0] === 'unmount') unmount(mounts[op[1]]);
				else if (op[0] === 'remove') page[op[1]].remove();
				else if (op[0] === 'move') {
					// an element is not moved into itself
					try {
						page[op[2]].append(page[op[1]]);
					} catch (e) {
						if (/** @type {any} */ (e).name !== 'HierarchyRequestError') throw e;
					}
				} else {
					if (op[0] === 'toggle') toggle();
					flushSync();
					if (op[0] === 'toggle') collect(page[ops[0][1]]);
					const styles = page.map((n) => [...n.childNodes].filter((c) => c.localName === 'style' && !own.has(c)).length);
					const message = \`program \${k} after \${JSON.stringify(ops.slice(0, i + 1))}\`;
					assert.deepEqual({ styles, props: propsOf(els) }, expected[at++], message);
				}
			});
			for (const m of mounts) unmount(m);
			// also those that the program moved into the target
			for (const n of page) if (n.localName === 'div') n.remove();
		});
	}
});
`
	);
}

// ---- one page, rendered on the server and on the client ---------------------------------------------

{
	const PAGE_COMP = COMPONENTS.length;
	/** The pairs: an instance of the second inside the \`div\` of an instance of the first. */
	const pairs = [[A, B], [B, A], [A, A], [E, F], [F, E], [E, E], [A, E], [E, A]];
	const letter = (/** @type {number} */ c) => COMPONENTS[c].file[0];
	const main = { filename: 'main.svelte', cssHash: null, injected: false, customElement: false, content: '', template: [] };
	const body = [el(0, 'main', [...pairs.map(([x, y]) => ({ inst: inst(x, [{ inst: inst(y) }]) })), { inst: inst(N) }, { inst: inst(H) }, { inst: inst(G) }])];
	const base = { components: [...components, main], nodes: PAGE, external: true };
	const tail = [{ mount: { t: MAIN, c: B, body: inst(B).body } }, { mount: { t: PLAIN, c: C, body: inst(C).body } }, 'flush', { destroy: { m: 0 } }, 'flush'];
	const [client, hydrated, elsewhere] = model([
		{ ...base, ops: [{ mount: { t: MAIN, c: PAGE_COMP, body } }, 'flush', ...tail] },
		{ ...base, server: { doc: 0, head: 1, target: MAIN, comp: PAGE_COMP, body, content: ['title'] }, ops: [{ hydrate: { t: MAIN, c: PAGE_COMP, body } }, 'flush', ...tail] },
		// the page came from the server; a component of it is mounted into a shadow tree and another document
		{ ...base, server: { doc: 0, head: 1, target: MAIN, comp: PAGE_COMP, body, content: ['title'] }, ops: [] }
	]);
	const states = [2, 5, 7].map((k) => expectation(client.states[k]));
	if (JSON.stringify(states) !== JSON.stringify([2, 5, 7].map((k) => expectation(hydrated.states[k])))) throw new Error('page: hydrating and mounting differ');
	const served = expectation(elsewhere.states[0]);
	if (![client, hydrated].every((x) => x.valid && x.free)) throw new Error('page: outside the hypotheses of the theorems');
	if (served.styles[1] !== states[0].styles[1] - 1) throw new Error('page: the server head has all style sheets but that of the custom element');
	/** The names in the \`animation-name\` declaration of the component of each \`p\` with the rules of a pair: equal exactly if the numbers are. */
	const names = [...new Set(client.components.map((/** @type {any} */ c) => c.animations[0]).filter(Boolean))];
	const animated = client.states[2].elements.map((/** @type {any} */ e) => ([A, B, E, F].includes(e.comp) && e.elem === 1 || e.comp === H ? names.indexOf(client.components[e.comp].animations[0]) : -1));
	for (const c of client.components) for (const a of c.animations) if (!c.keyframes.includes(a) || a === 'k') throw new Error('page: a reference to other keyframes');

	addComponents('page');
	files.set(
		'page/main.svelte',
		`<script>
	import { mount, unmount } from 'svelte';
${COMPONENTS.filter((x) => x.file !== 'T.svelte').map((x) => `	import ${x.file[0]} from './${x.file}';`).join('\n')}

	export const api = { mount, unmount, B, C };
</script>

<main>${pairs.map(([x, y]) => `<${letter(x)}><${letter(y)} /></${letter(x)}>`).join('')}<N /><H /><G /></main>
`
	);
	files.set(
		'page/test.js',
		`${HEADER}
/** The number of style elements in the head of server rendering. */
const served = ${served.styles[1]};
/**
 * After mounting or hydrating the page, and after mounting B and C beside it: the number of style elements that the head has, and for each element that
 * a component created, in order, the tracked properties that rules give it.
 * @type {Array<{ styles: number, props: string[] }>}
 */
const expected = ${JSON.stringify(states.slice(0, 2).map((x) => ({ styles: x.styles[1], props: x.props })))};
/** For each element of the page, a number for the keyframes that its \`animation-name\` refers to: different numbers stand for different names; -1 for none. */
const animated = ${JSON.stringify(animated)};
${TRACKED}
export default defineTest({
	spec: ["css.scope.per-component", "css.keyframes.per-component", "css.injected.hydrate", "css.injected.server", "css.output.external"],
	description: "Instances of components with the same text and different filenames inside each other: a rule of the one matches no element of the other, and their keyframes have different names; hydrating the page adds no second copy of a style element that the server rendered, only that of the component compiled as a custom element, which the server does not render, and neither does mounting its components again",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, instance }) {
		const { mount, unmount, B, C } = /** @type {any} */ (instance).api;
		// the style element of the harness with the external CSS is the one with the rules of E and F, which no component adds
		const count = () => document.head.querySelectorAll('style').length - 1;
		const els = [...target.querySelectorAll('*')];
		const read = () => els.map((el) => {
			const style = window.getComputedStyle(el);
			return Object.keys(tracked).filter((p) => style.getPropertyValue(p) === tracked[p]).join(' ');
		});
		assert.deepEqual({ styles: count(), props: read() }, expected[0]);

		/** @type {string[]} */
		const defined = [];
		for (const sheet of document.styleSheets) for (const rule of /** @type {any} */ (sheet).cssRules) if (rule.type === 7) defined.push(rule.name);
		/** @type {string[]} */
		const names = [];
		els.forEach((el, i) => {
			if (animated[i] < 0) return;
			const name = window.getComputedStyle(el).animationName;
			assert.ok(defined.includes(name) && name !== 'k', \`the keyframes \${name} of element \${i}\`);
			names[animated[i]] ??= name;
			assert.equal(name, names[animated[i]], \`the keyframes of element \${i}\`);
		});
		assert.equal(new Set(names).size, names.length, 'different components have different keyframes');

		const host = document.body.appendChild(document.createElement('div'));
		const mounted = [mount(B, { target })];
		els.push(target.lastElementChild ?? target);
		mounted.push(mount(C, { target: host }));
		els.push(host.firstElementChild ?? host);
		flushSync();
		assert.deepEqual({ styles: count(), props: read() }, expected[1]);
		for (const m of mounted) unmount(m);
		host.remove();
		assert.equal(count(), expected[1].styles);
	},

	// with fewer style elements than \`expected\`: none for the custom element
	testServer({ head, assert }) {
		assert.equal((head.match(/<style\\b/g) ?? []).length, served);
	}
});
`
	);
}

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
	console.log(`${cases.length + 1} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length + 1} tests`);
}
