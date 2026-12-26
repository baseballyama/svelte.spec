#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-10) for dynamic component elements, `unmount` with
 * `outro: true` and the intro option of `mount`, with transitions (chapter 15, sec-instantiatecomponentelement,
 * sec-component-mount).
 *
 * A case is a page (the input of formal/lean/SvelteRender/Pkg15Components10Command.lean): the template of a root component,
 * with elements that have transition directives, `#if` blocks, component elements and dynamic component elements, and
 * a list of events: writes of state followed by a flush, animation frames, and `unmount`. `svelte-model component-motion`
 * gives, after each event, the elements in document order with their texts, the instance that each `bind:this` holds,
 * what the elements and instances have logged, and the state of the promise. This script writes the same program as
 * components.
 *
 *   node tools/lean-packages/15-components-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-10';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs --------------------------------------------------------------------------------------

/** @typedef {number | { prop: number }} Ref A state variable of the page, or a prop. */
/** @typedef {{ in?: boolean, out?: boolean, global?: boolean, fn: number }} Dir */
/** @typedef {any} Node */
/** @typedef {{ set: [number, number[]][] } | { frame: number } | 'unmount'} Event */
/** @typedef {{ name: string, spec: string[], description: string, root: Node[], cfgs: number[][], init: [number, number[]][], intro?: boolean, events: Event[] }} Case */

/** @param {number} fn @param {boolean} [global] @returns {Dir} */
const both = (fn, global = false) => ({ in: true, out: true, fn, global });
/** @param {number} fn @param {boolean} [global] @returns {Dir} */
const outro = (fn, global = false) => ({ out: true, fn, global });
/** @param {number} fn @param {boolean} [global] @returns {Dir} */
const intro = (fn, global = false) => ({ in: true, fn, global });
/** @param {number} n @param {Dir[]} dirs @param {Ref} text @param {Node[]} kids @returns {Node} */
const el = (n, dirs, text, kids = []) => ({ el: n, dirs, text, kids });
/** @param {Ref} c @param {Node[]} kids @returns {Node} */
const iff = (c, kids) => ({ if: c, kids });
/** @param {number} n @param {Ref[]} args @param {Node[]} tmpl @returns {Node} */
const comp = (n, args, tmpl) => ({ comp: n, args, tmpl });
/** @param {number} n @param {Ref} value @param {Ref[]} args @param {Node[][]} cands @returns {Node} */
const dyn = (n, value, args, ...cands) => ({ dyn: n, value, args, cands });
/** @param {number} i @returns {Ref} */
const prop = (i) => ({ prop: i });
/** Writes, each a variable and its value: a number, or null. @param {(number | null)[][]} ws @returns {Event} */
const set = (...ws) => ({ set: ws.map(([v, x]) => [/** @type {number} */ (v), x === null ? [] : [x]]) });
/** @param {number} T @returns {Event} */
const frame = (T) => ({ frame: T });
/** @param {(number | null)[]} xs @returns {[number, number[]][]} */
const init = (...xs) => xs.map((x, i) => [i, x === null ? [] : [x]]);

/** Delay and duration of the transition functions 0, 1, ... : they end at different times. */
const CFGS = [
	[0, 100],
	[0, 200],
	[50, 100],
	[0, 0]
];

/** Every kind of place of a transition in an instance: the top level, a child instance at the top level, an element in an
 * element, a dynamic component element, a nested block (local and global), an `in:` directive.
 * @param {number} b The first number of its elements. @param {Ref} cond @param {Ref} text @param {Ref} inner */
const places = (b, cond, text, inner) => [
	el(b, [outro(0)], text, [el(b + 1, [both(1)], text)]),
	comp(b + 2, [text], [el(b + 3, [outro(2)], prop(0))]),
	el(b + 4, [intro(1)], text),
	iff(cond, [el(b + 5, [both(0)], text), el(b + 6, [both(1, true)], text), comp(b + 7, [text], [el(b + 8, [both(1)], prop(0))])]),
	dyn(b + 9, inner, [text], [el(b + 10, [outro(1)], prop(0)), iff(prop(0), [el(b + 11, [outro(2)], prop(0))])], [el(b + 12, [], prop(0))])
];

/** @type {Case[]} */
const cases = [
	{
		name: 'switch-outros',
		spec: ['component.dynamic.switch'],
		description: 'A switch creates an instance of the new component with the same props at once, after the old one. The old one stays until the global transitions and the local ones directly in its branch have ended, also those of a child instance and of a dynamic component element at its top level; the elements in its nested block stay without a transition, and nothing in it is updated',
		root: [el(1, [], 1), dyn(2, 0, [1, 2, 3], places(10, prop(1), prop(0), prop(2)), [el(3, [both(0)], prop(0)), iff(prop(1), [el(4, [both(0)], prop(0))])]), el(5, [], 1)],
		cfgs: CFGS,
		init: init(0, 7, 1, 0),
		events: [frame(1000), set([0, 1]), set([1, 8]), frame(1050), set([2, null]), frame(1100), frame(1150), frame(1200), frame(1300)]
	},
	{
		name: 'switch-without-outros',
		spec: ['component.dynamic.switch'],
		description: 'Without a transition that holds it, the old instance is destroyed in the flush of the switch: its only transitions are local in a nested block, or have no outro, or take no time; the props that the same flush writes are those of the new instance',
		root: [dyn(1, 0, [1], [el(2, [intro(0)], prop(0)), iff(2, [el(3, [both(0)], prop(0))])], [el(4, [outro(3, true)], prop(0))], [el(5, [], prop(0), [dyn(6, 3, [prop(0)], [el(7, [], prop(0))])])])],
		cfgs: CFGS,
		init: init(0, 7, 1, 0),
		events: [frame(1000), set([0, 1], [1, 8]), set([0, 2]), set([0, 0], [1, 9]), set([0, null]), set([1, 4]), set([0, 2])]
	},
	{
		name: 'same',
		spec: ['component.dynamic.same'],
		description: 'When the component name expression is evaluated again and gives the same component, the instance and its elements stay, no transition plays, and the texts follow the props, also those that the instance passes on',
		root: [dyn(1, 0, [1, 2], [el(2, [both(0)], prop(0)), comp(3, [prop(0)], [el(4, [both(0, true)], prop(0))]), dyn(5, prop(1), [prop(0)], [el(6, [], prop(0))], [el(7, [outro(0)], prop(0))])], [el(8, [], prop(0))])],
		cfgs: CFGS,
		init: init(0, 7, 0),
		events: [frame(1000), set([0, 0]), set([0, 0], [1, 8]), set([1, 9]), set([2, 1], [0, 0]), set([2, 1], [1, 3]), set([2, 0]), set([0, 0], [1, 4]), frame(1100)]
	},
	{
		name: 'resume-binding',
		spec: ['component.bind.this.dynamic-resume', 'component.dynamic.switch'],
		description: 'A switch back during the outro shows the old instance again with the current props and creates none: bind:this keeps the instance of the other component, and is null when that one has gone, until a switch creates an instance',
		root: [dyn(1, 0, [1], [el(2, [outro(1)], prop(0))], [el(3, [both(0)], prop(0)), comp(4, [prop(0)], [el(5, [], prop(0))])], [el(6, [], prop(0))])],
		cfgs: CFGS,
		init: init(0, 7),
		events: [frame(1000), set([0, 1]), frame(1050), set([1, 8]), set([0, 0]), frame(1100), set([1, 9]), frame(1150), set([1, 3]), set([0, 2]), frame(1200), set([0, 0]), frame(1250), set([0, 2]), frame(1450)]
	},
	{
		name: 'resume-binding-at-once',
		spec: ['component.bind.this.dynamic-resume'],
		description: 'A switch back from an instance without outros: the binding is null at once, although the resumed instance is shown; in a nested component whose name expression reads a prop',
		root: [comp(7, [0, 1], [dyn(1, prop(0), [prop(1)], [el(2, [outro(1)], prop(0))], [el(3, [], prop(0))])])],
		cfgs: CFGS,
		init: init(0, 7),
		events: [frame(1000), set([0, 1]), frame(1050), set([0, 0]), frame(1100), set([0, 0], [1, 8]), set([0, null]), frame(1200), set([0, 0]), frame(1500)]
	},
	{
		name: 'unmount-outros',
		spec: ['component.unmount.outro'],
		description: 'unmount with outro: true plays the global outros and the local ones directly in the root, also of child instances and of a dynamic component element at its top level; the elements in a nested block stay without a transition. Writes in the meantime change nothing, and the promise is resolved when the content has been removed',
		root: places(10, 1, 0, 2),
		cfgs: CFGS,
		init: init(7, 1, 0),
		events: [frame(1000), 'unmount', set([0, 8], [1, null], [2, 1]), frame(1050), frame(1100), frame(1150), frame(1200), frame(1300)]
	},
	{
		name: 'unmount-outros-leaving',
		spec: ['component.unmount.outro'],
		description: 'unmount with outro: true during an intro reverses it; content that was already leaving is not played again, and if its outro lasts longer it is removed with the rest',
		root: [el(1, [both(0)], 0), dyn(2, 1, [0], [el(3, [outro(1)], prop(0))], [el(4, [both(0, true)], prop(0))])],
		cfgs: CFGS,
		init: init(7, 0),
		events: [frame(50), set([1, 1]), frame(100), 'unmount', frame(150), frame(200), frame(300)]
	},
	...[
		{ name: 'unmount-none', root: [el(1, [], 0), comp(2, [0], [el(3, [], prop(0))]), dyn(4, 1, [0], [], [el(5, [], prop(0))])], what: 'without transitions' },
		{ name: 'unmount-none-nested', root: [iff(1, [el(1, [both(0)], 0), dyn(2, 1, [0], [], [el(3, [outro(1)], prop(0))])]), el(4, [intro(0)], 0)], what: 'whose only outros are local ones in a nested block' },
		{ name: 'unmount-none-instant', root: [el(1, [outro(3)], 0), iff(1, [el(2, [outro(3, true)], 0)])], what: 'whose outros take no time' }
	].map(({ name, root, what }) => ({
		name,
		spec: ['component.unmount.outro-none'],
		description: `unmount with outro: true of content ${what} removes it before it returns, with all teardowns, and the promise is already resolved`,
		root,
		cfgs: CFGS,
		init: init(7, 1),
		events: /** @type {Event[]} */ ([frame(1000), 'unmount', set([0, 8]), frame(1100)])
	})),
	...[true, false].map((intro) => ({
		name: intro ? 'mount-intro' : 'mount-intro-false',
		spec: ['component.mount.intro'],
		description: intro
			? 'mount without an intro option plays the global intros of the content and the local ones that are not in a nested block, also of child instances and of a dynamic component element at the top level'
			: 'mount with intro: false plays no intro of the content, also no global one; content that later flushes create plays its intros',
		root: [el(1, [outro(0)], 0), ...places(10, 1, 0, 2), dyn(3, 3, [0], [el(4, [both(2)], prop(0)), iff(1, [el(5, [both(0)], prop(0))])])],
		cfgs: CFGS,
		init: init(7, 1, 0, 0),
		// the default is the subject of the test, so mount gets no intro option
		...(intro ? {} : { intro }),
		events: [frame(50), frame(100), frame(150), frame(200), set([1, null], [3, null]), frame(250), frame(350), set([1, 1], [3, 0]), frame(400), frame(450), frame(500)]
	}))
];

// ---- random pages ----------------------------------------------------------------------------------

/** @param {number} seed @returns {(n: number) => number} */
function random(seed) {
	let s = seed * 2654435761;
	return (n) => {
		s = (s + 0x6d2b79f5) | 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return Math.floor((((t ^ (t >>> 14)) >>> 0) / 4294967296) * n);
	};
}

/** @param {number} seed @returns {{ root: Node[], cfgs: number[][], init: [number, number[]][], intro: boolean, events: Event[] }} */
function page(seed) {
	const below = random(seed);
	let n = 0;
	// variables 0 to 2 are components, 3 and 4 conditions, 5 and 6 texts
	/** @typedef {{ dyn: Ref[], cond: Ref[], text: Ref[] }} Scope */
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[below(xs.length)];
	const dirs = () => (below(3) ? [{ ...pick([both, both, outro, intro])(below(CFGS.length)), global: below(3) === 0 }] : []);
	/** @param {number} depth @param {Scope} s @returns {Node[]} */
	const nodes = (depth, s) => Array.from({ length: 1 + below(depth > 1 ? 3 : 2) }, () => node(depth, s));
	/** @param {number} depth @param {Scope} s @returns {Node} */
	const node = (depth, s) => {
		const kind = depth ? below(6) : 0;
		if (kind < 2) return el(++n, dirs(), pick(s.text), depth && below(3) === 0 ? nodes(depth - 1, s) : []);
		if (kind === 2) return iff(pick(s.cond), nodes(depth - 1, s));
		const args = [pick(s.dyn), pick(s.cond), pick(s.text)];
		/** @type {Scope} */
		const inside = { dyn: [prop(0)], cond: [prop(1)], text: [prop(2)] };
		if (kind === 3) return comp(++n, args, nodes(depth - 1, inside));
		return dyn(++n, pick(s.dyn), args, nodes(depth - 1, inside), nodes(depth - 1, inside));
	};
	const root = [dyn(++n, 0, [1, 3, 5], ...[0, 0].map(() => nodes(2, { dyn: [prop(0)], cond: [prop(1)], text: [prop(2)] }))), ...nodes(3, { dyn: [0, 1, 2], cond: [3, 4], text: [5, 6] })];
	const value = (/** @type {number} */ v) => (v < 3 ? pick([0, 1, 0, 1, null]) : v < 5 ? pick([1, null]) : 1 + below(9));
	/** @type {Event[]} */
	const events = [];
	let time = 0;
	const ticks = (/** @type {number} */ k) => {
		for (let i = 0; i < k; i++) events.push(frame((time += 50)));
	};
	for (let i = 0; i < 9; i++) {
		if (i) ticks(pick([0, 1, 2, 3, 5]));
		const vs = [0, 1, 2, 3, 4, 5, 6].filter((v) => below(v === 0 ? 2 : 4) === 0);
		events.push(set(...(vs.length ? vs : [below(3)]).map((v) => [v, value(v)])));
	}
	ticks(below(3));
	events.push('unmount');
	ticks(5);
	return { root, cfgs: CFGS, init: init(0, 1, 0, 1, below(2) ? 1 : null, 5, 6), intro: below(3) > 0, events };
}

const RANDOM = Number(process.env.RANDOM_CASES ?? 14);
const SEED = Number(process.env.RANDOM_SEED ?? 1);
for (let i = 0; i < RANDOM; i++) {
	cases.push({
		name: `random-${i}`,
		spec: ['component.dynamic.switch', 'component.dynamic.same', 'component.bind.this.dynamic-resume', 'component.unmount.outro', 'component.mount.intro'],
		description: 'A random page: switches of nested dynamic component elements, changes of blocks and props while outros play, and unmount with outro: true at the end',
		...page(SEED + i)
	});
}

/** @typedef {{ dom: string, binds: [number, number | null][], log: [number, string][], promise: boolean | null, outros: number[] }} Obs */
/** @type {Obs[][]} */
const answers = JSON.parse(
	execFileSync(BIN, ['component-motion'], {
		input: JSON.stringify(cases.map((c) => ({ ...c, fns: c.cfgs.map((_, i) => i) }))),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);

/**
 * The end events of a random page whose dispatch depends on the order of two animations that end at the same time, for each step: an
 * element whose configuration has a delay ends a run in the step that removes it, together with a run of another element. At a
 * tie the specification takes the animation that was created first, which for a run with a delay is created when the delay ends,
 * and the model the run that was requested first. If the other
 * run removes the element first, the event is not dispatched. These lines are not compared; all others of the page are.
 * @param {Case} c @param {Obs[]} answer @returns {string[][]}
 */
function ties(c, answer) {
	/** @type {Set<number>} */
	const delayed = new Set();
	JSON.stringify(c.root, (_, n) => {
		if (n?.dirs?.some((/** @type {any} */ d) => c.cfgs[d.fn][0] > 0)) delayed.add(2 * n.el);
		return n;
	});
	return answer.map(({ log }) => {
		if (!c.name.startsWith('random-')) return [];
		const ends = log.filter(([, what]) => what === 'outroend' || what === 'introend');
		if (new Set(ends.map(([id]) => id)).size < 2) return [];
		return ends.filter(([id]) => delayed.has(id) && log.some(([x, what]) => x === id && what === 'teardown')).map(([id, what]) => `e${id / 2} ${what}`);
	});
}

// ---- the files -------------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/15-components-10.js from the Lean model\n// (formal/lean/SvelteRender/Pkg15Components10*.lean, Annex D). Do not edit: regenerate.\n`;

/** @type {Map<string, string>} */
const files = new Map();

/** @param {Case} c */
const pageCode = (c) => `// ${HEADER}
/** The state variables: [n], or [] for null. Every write is a new array, so that what reads it is evaluated again. */
class Cell {
	value = $state.raw([]);
	constructor(value) {
		this.value = value;
	}
}
const cells = ${JSON.stringify(c.init.map(([, x]) => x))}.map((x) => new Cell(x));
export const read = (i) => cells[i].value;
export const write = (writes) => {
	for (const [i, x] of writes) cells[i].value = x;
};
export const text = (x) => x.join('');

/** What the elements ("e1") and the instances ("c1") do. */
export const log = [];

/** The transition functions. */
${c.cfgs.map(([delay, duration], i) => `export const f${i} = (node) => {\n\tlog.push(\`e\${node.id} call\`);\n\treturn { delay: ${delay}, duration: ${duration} };\n};`).join('\n')}

/** Logs the transition events of an element and its removal. */
export const element = (node) => {
	const { id } = node;
	return () => log.push(\`e\${id} teardown\`);
};
export const event = (e) => log.push(\`e\${e.target.id} \${e.type}\`);

/** The instances get numbers in the order in which they are created. */
let count = 0;
export const number = () => count++;
/** The values of bind:this. */
export const bound = {};
`;

/** @param {Case} c @returns {void} */
function writeComponents(c) {
	/** @param {string} name @param {number} n @param {number} props @param {Node[]} tmpl */
	const component = (name, n, props, tmpl) => {
		/** @type {string[]} */
		const imports = [];
		/** @type {string[]} */
		const script = [];
		/** @param {Ref} r */
		const ref = (r) => (typeof r === 'number' ? `read(${r})` : `p${r.prop}`);
		/** @param {Node[]} ns @returns {string[]} */
		const nodes = (ns) =>
			ns.flatMap((m) => {
				if (m.el !== undefined) {
					const dirs = m.dirs.map((/** @type {Dir} */ d) => ` ${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:f${d.fn}${d.global ? '|global' : ''}`).join('');
					const events = m.dirs.length ? ' onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}' : '';
					return [`<i id="${m.el}"${dirs}${events} {@attach element}>{text(${ref(m.text)})}${m.kids.length ? '' : '</i>'}`, ...(m.kids.length ? [...nodes(m.kids).map((l) => `\t${l}`), '</i>'] : [])];
				}
				if (m.if !== undefined) return [`{#if ${ref(m.if)}.length}`, ...nodes(m.kids).map((l) => `\t${l}`), '{/if}'];
				const args = m.args.map((/** @type {Ref} */ r, /** @type {number} */ i) => ` p${i}={${ref(r)}}`).join('');
				if (m.comp !== undefined) {
					component(`C${m.comp}`, m.comp, m.args.length, m.tmpl);
					imports.push(`C${m.comp}`);
					return [`<C${m.comp}${args} bind:this={bound[${m.comp}]} />`];
				}
				const names = m.cands.map((/** @type {Node[]} */ t, /** @type {number} */ i) => {
					component(`C${m.dyn}_${i}`, m.dyn, m.args.length, t);
					return `C${m.dyn}_${i}`;
				});
				imports.push(...names);
				script.push(`const d${m.dyn} = {`, `\tget current() {`, `\t\treturn [${names.join(', ')}][${ref(m.value)}[0]];`, '\t}', '};');
				return [`<d${m.dyn}.current${args} bind:this={bound[${m.dyn}]} />`];
			});
		const body = nodes(tmpl);
		const all = `${body.join('\n')}\n${script.join('\n')}`;
		const used = ['bound', 'element', 'event', ...c.cfgs.map((_, i) => `f${i}`), 'read', 'text'].filter((s) => new RegExp(`\\b${s}\\b`).test(all));
		const lines = [
			"import { onDestroy } from 'svelte';",
			`import { ${[...used, 'log', 'number'].sort().join(', ')} } from './page.svelte.js';`,
			...imports.map((i) => `import ${i} from './${i}.svelte';`),
			'',
			...(props ? [`let { ${Array.from({ length: props }, (_, i) => `p${i}`).join(', ')} } = $props();`] : []),
			'export const instance = number();',
			`onDestroy(() => log.push('c${n} teardown'));`,
			...script
		];
		files.set(`${c.name}/${name}.svelte`, `<svelte:options runes={true} />\n\n<script>\n${lines.map((l) => (l ? `\t${l}` : '')).join('\n')}\n</script>\n\n${body.join('\n')}\n`);
	};
	component('Root', 0, 0, c.root);
}

/** @param {[number, string][]} log The entries in the order of the elements and instances, and of the time for each. */
const logLines = (log) => log.map(([id, e]) => `${id % 2 ? 'c' : 'e'}${id >> 1} ${e}`).sort((a, b) => (a.split(' ')[0] < b.split(' ')[0] ? -1 : a.split(' ')[0] > b.split(' ')[0] ? 1 : 0));

/** @param {Event | null} e */
const title = (e) => (e === null ? 'mount' : e === 'unmount' ? 'unmount, { outro: true }' : 'frame' in e ? `frame at ${e.frame}` : `write ${JSON.stringify(e.set)}`);

cases.forEach((c, i) => {
	const answer = answers[i];
	files.set(`${c.name}/page.svelte.js`, pageCode(c));
	writeComponents(c);
	files.set(
		`${c.name}/main.svelte`,
		`<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { bound, log, write } from './page.svelte.js';
	import Root from './Root.svelte';

	const host = document.createElement('div');
	let app;
	let promise = null;

	/** The elements in document order: number, text and content. */
	const show = (node) =>
		Array.from(node.children, (n) => \`\${n.id}=\${Array.from(n.childNodes, (t) => (t.nodeType === 3 ? t.data.trim() : '')).join('')}(\${show(n)})\`).join('');

	export const start = () => void (app = mount(Root, { target: host${c.intro === undefined ? '' : `, intro: ${c.intro}`} }));
	export const set = write;
	export function end(probe) {
		promise = 'pending';
		// the second callback is registered last, so it is called first exactly if the promise is still pending
		unmount(app, { outro: true }).then(() => (promise = \`resolved, \${host.childNodes.length} nodes\`));
		if (probe) Promise.resolve().then(() => log.push(\`promise \${promise}\`));
	}
	export const dom = () => show(host);
	/** By element and instance: in which order different ones do something is not compared here. */
	export const logged = () => log.splice(0).sort((a, b) => (a.split(' ')[0] < b.split(' ')[0] ? -1 : a.split(' ')[0] > b.split(' ')[0] ? 1 : 0));
	export const bindings = () => Object.entries(bound).map(([n, app]) => \`\${n}:\${app?.instance ?? null}\`).join(' ');
	export const settled = () => promise;
</script>
`
	);
	const all = [null, ...c.events];
	// A run whose configuration has a delay or a duration finishes later than the call that requests it, even if nothing is left to play (an
	// outro that interrupts an intro at its start): only transition.run.zero and component.unmount.outro-none are synchronous. The model
	// has one state for each time, so what is gone when the call returns, and whether the promise is resolved then,
	// is compared only if no such run finished; the state after the step is always compared.
	/** @type {Set<number>} */
	const timed = new Set();
	JSON.stringify(c.root, (_, n) => {
		if (n?.dirs?.some((d) => c.cfgs[d.fn].some((x) => x > 0))) timed.add(2 * n.el);
		return n;
	});
	/** @param {number} j */
	const sync = (j) => all[j] === 'unmount' && !answer[j].log.some(([id, what]) => what === 'outroend' && timed.has(id));
	const open = ties(c, answer);
	const rows = answer.map((o, j) => {
		const e = all[j];
		const p = o.promise === null ? null : o.promise ? 'resolved, 0 nodes' : 'pending';
		return `\t// ${title(e)}\n\t{ dom: ${JSON.stringify(o.dom)}, bindings: ${JSON.stringify(o.binds.sort((a, b) => a[0] - b[0]).map(([n, x]) => `${n}:${x}`).join(' '))}, log: ${JSON.stringify([...logLines(o.log).filter((l) => !open[j].includes(l)), ...(sync(j) ? [`promise ${p}`] : [])])}, promise: ${JSON.stringify(p)}${open[j].length ? `, open: ${JSON.stringify(open[j])}` : ''} }`;
	});
	/** @param {Event | null} e @param {number} j */
	const act = (e, j) => (e === null ? 'instance.start();' : e === 'unmount' ? `instance.end(${sync(j)});` : 'frame' in e ? `raf.tick(${e.frame});` : `instance.set(${JSON.stringify(e.set)});`);
	files.set(
		`${c.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';

/** After each event: the elements as "number=text(content)", the number of the instance that each bind:this holds, the log and the promise; "open" has the end events that depend on the order of two animations that end at the same time, which are not compared. */
const expected = [
${rows.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client mode only: the root is mounted by a call of mount)`)},
	kind: 'runtime',
	modes: ['client'],

	async test({ instance, assert, flushSync, raf }) {
		let i = 0;
		const check = async (sync) => {
			const { dom, open = [], ...rest } = expected[i];
			// what unmount removes without an outro that takes time is gone when it returns, without a flush
			if (sync) assert.deepEqual({ step: i, dom: instance.dom() }, { step: i, dom });
			flushSync();
			await new Promise((resolve) => setTimeout(resolve));
			assert.deepEqual({ step: i, dom: instance.dom(), bindings: instance.bindings(), log: instance.logged().filter((l) => !open.includes(l)), promise: instance.settled() }, { step: i++, dom, ...rest });
		};
${all.map((e, j) => `\t\t${act(e, j)}\n\t\tawait check(${sync(j)});`).join('\n')}
	}
});
`
	);
});

// ---- write or compare --------------------------------------------------------------------------------


/** @param {string} dir @param {string} prefix @returns {string[]} */
function list(dir, prefix = '') {
	if (!fs.existsSync(dir)) return [];
	return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name), `${prefix}${e.name}/`) : [`${prefix}${e.name}`]));
}

const count = new Set([...files.keys()].map((f) => f.split('/')[0])).size;
if (check) {
	const problems = [];
	for (const [name, text] of files) {
		const file = path.join(OUT, name);
		if (!fs.existsSync(file)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(file, 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of list(OUT)) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(`${NAME}: not up to date\n${problems.map((p) => `  ${p}`).join('\n')}`);
		process.exit(1);
	}
	console.log(`${NAME}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		const file = path.join(OUT, name);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
	console.log(`${NAME}: wrote ${count} tests`);
}
