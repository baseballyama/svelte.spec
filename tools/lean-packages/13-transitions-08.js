#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-08) for the intros that play from
 * the Lean model: `svelte-model transition-intros` (formal/lean/SvelteRender/Pkg13Transitions08*.lean).
 *
 * A scenario is a template of elements with transition directives in if, key, await and each blocks,
 * render tags, dynamic components, `<svelte:element>`s and content that waits for a promise; operations:
 * flushes that write state (a promise settles the same way) and the end of outros; and the runs: `mount`
 * or `hydrate` with a value of the `intro` option or without it. The component and the input of the model
 * are written from the same description.
 *
 * After the mount and each operation the test compares the transitions that have started (the introstart
 * and outrostart events, sorted: the order of different transitions in one flush is
 * implementation-defined) and the elements in the document.
 *
 * The component that the harness mounts or hydrates is only used for its server-rendered HTML: each run
 * mounts or hydrates the component again, with its own state, in its own target.
 *
 * Left out, because the implementation decides or has a known defect: intros in the pending content of an
 * await block (it is created after the first run of the block, Annex E) and `<svelte:element>` with the
 * option false (NOTE of sec-transition-intro-option).
 *
 * Families: hand-written scenarios (SCENARIOS), random-*, and defect-*: expected failures of the reference.
 * It creates the content of a block whose expression waits for a promise after `mount` has returned, with
 * intros also when the option is false (transition.intro.async).
 *
 *   node tools/lean-packages/13-transitions-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();
const js = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * `wrap` puts nodes in a construct that is neither a removable unit nor a scoping block; the model gets
 * the nodes. `short` elements have shorter transitions, so that their outros end first.
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean }} Dir
 * @typedef {{ el: number, dirs: Dir[], kids: Node_[], short?: boolean }} El
 * @typedef {{ blk: string, x: number, bodies: Node_[][], clauses?: number, else?: boolean, how?: 'script' | 'template' | 'boundary', needs?: number }} Block
 * @typedef {{ wrap: 'comp' | 'boundary' | 'snippet', kids: Node_[] }} Wrap
 * @typedef {El | Block | Wrap} Node_
 * @typedef {{ flush: [number, number[]][] } | { ends: 'all' | 'short' }} Op
 * @typedef {{ api: 'mount' | 'hydrate', intro?: boolean }} RunOf
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: number[][], ops: Op[], runs: RunOf[] }} Scenario
 */

// ---- the component -------------------------------------------------------------------------------
/** @param {Scenario} s @returns {Record<string, string>} */
function sources(s) {
	/** @type {Record<string, string>} */
	const out = {};
	/** @type {Map<number, string>} */
	const promises = new Map();
	let count = 0;
	let async_ = false;

	/** @typedef {{ imports: string[], script: string[], keys: string[] }} File */
	/** @param {string} name @param {File} file @param {string} body */
	const component = (name, file, body) =>
		`<script>\n${file.imports.map((l) => `\t${l}\n`).join('')}\timport { t } from './trace.svelte.js';\n\n\tlet { g, path } = $props();\n${file.script.map((l) => `\t${l}\n`).join('')}</script>\n\n${body}\n`;
	/** Writes a component and returns its name. @param {Node_[]} ns @param {File} file */
	const child = (ns, file) => {
		const name = `C${++count}`;
		/** @type {File} */
		const own = { imports: [], script: [], keys: [] };
		const body = list(ns, own);
		out[`${name}.svelte`] = component(name, own, body);
		file.imports.push(`import ${name} from './${name}.svelte';`);
		return name;
	};
	const label = (/** @type {File} */ file) => `{path}${file.keys.map((k) => `.{${k}}`).join('')}`;
	/** @param {El} e @param {File} file */
	const attributes = (e, file) =>
		[
			`data-l="e${e.el}${label(file)}"`,
			...e.dirs.map((d) => `${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:t${d.global ? '|global' : ''}${e.short ? '={{ duration: 50 }}' : ''}`),
			...(e.dirs.length ? ['onintrostart={g.log}', 'onoutrostart={g.log}'] : [])
		].join(' ');
	return build();

	function build() {
		/** @type {File} */
		const file = { imports: [], script: [], keys: [] };
		const [first] = s.prog;
		let body;
		if ('blk' in first && first.how && first.how !== 'boundary') {
			async_ = true;
			promises.set(first.x, 'later');
			if (first.how === 'script') file.script.push('', `await g.p${first.x};`);
			body = (first.how === 'template' ? `<i>{await g.p${first.x}}</i>\n` : '') + list(first.bodies[1], file);
		} else body = list(s.prog, file);
		out['main.svelte'] = `<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
${file.imports.map((l) => `\t${l}\n`).join('')}	import { State, t } from './trace.svelte.js';

	let { g = ${[...promises.values()].includes('later') ? 'new State(true)' : 'new State()'} } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
${file.script.map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>

${body}
`;
		const later = [...promises].filter(([, kind]) => kind === 'later').map(([v]) => v);
		const fields = s.vars.map((v, i) => {
			const kind = promises.get(i);
			if (kind === 'later') return `\t/** The promise that content waits for. @type {Promise<string>} */\n\tp${i};\n`;
			return `\tv${i} = $state.raw(${kind === 'await' ? (v.length ? `'value'` : 'this.promise()') : js(v)});\n`;
		});
		out['trace.svelte.js'] = `/** A transition. @param {Element} _ @param {{ duration?: number }} [options] */
export const t = (_, { duration = 1000 } = {}) => ({ duration });

/** The state of one instance of the component. */
export class State {
	/** The starts of transitions. @type {string[]} */
	starts = [];
	/** @type {((value: any) => void) | undefined} */
	resolve;
	/** @type {((error: any) => void) | undefined} */
	reject;
${fields.join('')}
${later.length ? `	/** @param {boolean} [settled] whether the promises have settled */
	constructor(settled = false) {
${later.map((v) => `		this.p${v} = settled ? Promise.resolve('ready') : this.promise();\n`).join('')}	}

` : ''}	/** A promise that \`write\` settles. */
	promise() {
		return new Promise((resolve, reject) => {
			this.resolve = resolve;
			this.reject = reject;
		});
	}

	/** Logs a transition event. @param {any} e */
	log = (e) => {
		this.starts.push(\`\${e.type.replace('start', '')} \${e.target.dataset.l}\`);
	};

	/** Writes variables; the value of a promise is [] pending, [1] fulfilled, [2] rejected. @param {[number, number[]][]} values */
	write(values) {
		for (const [n, v] of values) {
			if (![${[...promises.keys()].join(', ')}].includes(n)) /** @type {any} */ (this)['v' + n] = v;
			else if (v.length === 0) /** @type {any} */ (this)['v' + n] = this.promise();
			else if (v[0] === 1) this.resolve?.('value');
			else this.reject?.('error');
		}
	}
}
`;
		return Object.assign(out, { async: async_ });
	}

	/** @param {Node_[]} ns @param {File} file @returns {string} */
	function list(ns, file) {
		return ns.map((n) => one(n, file)).join('\n');
	}
	/** @param {Node_[]} ns @param {File} file */
	function block(ns, file) {
		return ns.length ? '\n' + list(ns, file).split('\n').map((l) => '\t' + l).join('\n') + '\n' : '';
	}
	/** @param {Node_} n @param {File} file @returns {string} */
	function one(n, file) {
		if ('el' in n) return `<div ${attributes(n, file)}>${block(n.kids, file)}</div>`;
		const pass = () => `{g} path="${label(file)}"`;
		if ('wrap' in n) {
			if (n.wrap === 'comp') return `<${child(n.kids, file)} ${pass()} />`;
			if (n.wrap === 'boundary') return `<svelte:boundary>${block(n.kids, file)}</svelte:boundary>`;
			const name = `s${++count}`;
			return `{#snippet ${name}()}${block(n.kids, file)}{/snippet}\n{@render ${name}()}`;
		}
		// a block whose expression waits for the promise: `(await g.p0, g.v1)`
		if (n.blk === 'wait') return one({ .../** @type {Block} */ (n.bodies[1][0]), needs: n.x }, file);
		const plain = `g.v${n.x}`;
		const v = n.needs === undefined ? plain : `(await g.p${n.needs}, ${plain})`;
		const { bodies } = n;
		if (n.blk === 'if') {
			const clauses = bodies.slice(1).map((b, i) => `{${i ? ':else if' : '#if'} ${i ? plain : v}[0] === ${i + 1}}${block(b, file)}`);
			return `${clauses.join('')}${n.else ? `{:else}${block(bodies[0], file)}` : ''}{/if}`;
		}
		if (n.blk === 'key') return `{#key ${v}[0]}${block(bodies[0], file)}{/key}`;
		if (n.blk === 'await') {
			promises.set(n.x, 'await');
			return `{#await ${v}}${block(bodies[0], file)}{:then}${block(bodies[1], file)}{:catch}${block(bodies[2], file)}{/await}`;
		}
		if (n.blk === 'each') {
			const k = `k${file.keys.length + 1}`;
			return `{#each ${v} as ${k} (${k})}${block(bodies[0], { ...file, keys: [...file.keys, k] })}${n.else ? `{:else}${block(bodies[1], file)}` : ''}{/each}`;
		}
		if (n.blk === 'render') {
			const names = bodies.slice(1).map(() => `s${++count}`);
			return `${bodies.slice(1).map((b, i) => `{#snippet ${names[i]}()}${block(b, file)}{/snippet}\n`).join('')}{@render [null, ${names.join(', ')}][${v}[0] ?? 0]?.()}`;
		}
		if (n.blk === 'comp') {
			const names = bodies.slice(1).map((b) => child(b, file));
			const name = `D${++count}`;
			file.script.push(`const ${name} = $derived([null, ${names.join(', ')}][${v}[0] ?? 0]);`);
			return `<${name} ${pass()} />`;
		}
		if (n.blk === 'dyn') {
			const e = /** @type {El} */ (bodies[0][0]);
			return `<svelte:element this={[null, 'section', 'article', 'main'][${v}[0] ?? 0]} ${attributes(e, file)}>${block(e.kids, file)}</svelte:element>`;
		}
		if (n.how !== 'boundary') throw new Error('content that waits for a promise');
		async_ = true;
		promises.set(n.x, 'later');
		return `<svelte:boundary>${block(bodies[1], file).trimEnd()}\n\t<i>{await g.p${n.x}}</i>\n\t{#snippet pending()}${block(bodies[0], file)}{/snippet}\n</svelte:boundary>`;
	}
}

// ---- the model -----------------------------------------------------------------------------------
/** @param {Node_[]} ns @returns {any[]} */
const model = (ns) => ns.flatMap((n) => ('wrap' in n ? model(n.kids) : 'el' in n ? [{ ...n, kids: model(n.kids) }] : [{ ...n, bodies: n.bodies.map(model) }]));
/** The ids of the short elements. @param {Node_[]} ns @returns {number[]} */
const shorts = (ns) => ns.flatMap((n) => ('wrap' in n ? shorts(n.kids) : 'el' in n ? [...(n.short ? [n.el] : []), ...shorts(n.kids)] : n.bodies.flatMap(shorts)));

// ---- scenarios -----------------------------------------------------------------------------------
let ids = 0;
/** @param {string} dirs a list of `in`, `out`, `both`, with `!` for a global one @param {Node_[]} [kids] @param {boolean} [short] @returns {El} */
const el = (dirs, kids = [], short) => ({
	el: ++ids,
	dirs: dirs.split(' ').filter(Boolean).map((d) => ({ ...(d.startsWith('out') ? {} : { in: true }), ...(d.startsWith('in') ? {} : { out: true }), ...(d.endsWith('!') ? { global: true } : {}) })),
	kids,
	...(short ? { short } : {})
});
/** @param {string} blk @param {number} x @param {Node_[][]} bodies @param {Partial<Block>} [more] @returns {Block} */
const blk = (blk, x, bodies, more = {}) => ({ blk, x, bodies, ...(blk === 'if' ? { clauses: bodies.length - 1 } : {}), ...more });
/** An if block with one clause. @param {number} x @param {Node_[]} kids */
const iff = (x, kids) => blk('if', x, [[], kids]);
/** @param {Wrap['wrap']} wrap @param {Node_[]} kids @returns {Wrap} */
const wrap = (wrap, kids) => ({ wrap, kids });
/** A block whose expression waits for the promise 0. @param {Block} b */
const wait = (b) => blk('wait', 0, [[], [b]]);
/** @param {[number, number[]][]} values @returns {Op} */
const write = (...values) => ({ flush: values });
/** @type {Op} */
const end = { ends: 'all' };
/** A local and a global intro. */
const pair = () => [el('in'), el('in!')];
/** @type {RunOf[]} */
const ALL = [{ api: 'mount' }, { api: 'mount', intro: true }, { api: 'mount', intro: false }, { api: 'hydrate' }, { api: 'hydrate', intro: true }, { api: 'hydrate', intro: false }];
/** @type {RunOf[]} */
const OFF = [{ api: 'mount', intro: false }, { api: 'hydrate' }, { api: 'hydrate', intro: false }];
/** @type {RunOf[]} */
const ON = [{ api: 'mount' }, { api: 'hydrate', intro: true }];
const OPTION = ['transition.intro.mount-option', 'transition.intro.hydrate-option', 'transition.intro.after-mount'];
const LOCAL = ['transition.intro.global', 'transition.intro.local'];

/** Every scoping block with a local and a global intro in each of its units; the variables start at `x`. @param {number} x */
const scoping = (x) => [
	blk('if', x, [pair(), pair(), pair()], { else: true }),
	blk('key', x + 1, [pair()]),
	blk('each', x + 2, [pair(), pair()], { else: true }),
	blk('await', x + 3, [[el('')], pair(), pair()])
];
/** Every other construct that adds content. @param {number} x */
const transparent = (x) => [
	blk('render', x, [[], pair(), [iff(0, pair()), ...pair()]]),
	blk('comp', x + 1, [[], [...pair(), blk('key', 0, [pair()])], pair()]),
	blk('dyn', x + 2, [[el('in', [el('in!'), wrap('comp', pair())])]])
];

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'blocks',
		spec: [...LOCAL, ...OPTION],
		description: 'Local and global intros at the top level, in every unit of every scoping block, and in blocks that an if block creates, for every value of the intro option; later updates play them whatever the option',
		vars: [[1], [2], [1], [1, 2], [1], [], [3], [1], [5], [1]],
		prog: [el('in', pair()), ...scoping(1), iff(5, [...pair(), wrap('snippet', scoping(6)), wrap('boundary', pair())]), iff(0, pair())],
		runs: ALL,
		ops: [
			end,
			write([1, [1]], [2, [2]], [3, [2, 3]]), end,
			write([1, []], [3, []], [5, [1]]), end,
			write([6, [1]], [7, [2]], [8, [5, 6]]), end,
			write([8, []], [0, []]), end,
			write([5, []]), end,
			write([5, [1]], [0, [1]]), end
		]
	},
	{
		name: 'await',
		spec: LOCAL,
		description: 'The local intros of the then and catch branches of an await block play when the promise settles, also when the block was created together with an if block, and not for a value that is not a promise',
		vars: [[], [], [1]],
		prog: [iff(0, [blk('await', 1, [[el('')], [...pair(), iff(2, pair())], pair()])])],
		runs: ON,
		ops: [write([0, [1]]), write([1, [1]]), end, write([1, []]), end, write([1, [2]]), end]
	},
	{
		name: 'await-top',
		spec: [...LOCAL, 'transition.intro.after-mount'],
		description: 'A promise that settles after mount or hydrate has returned plays the local and global intros of the branch whatever the option',
		vars: [[]],
		prog: [blk('await', 0, [[el('')], pair(), []])],
		runs: ALL,
		ops: [write([0, [1]]), end]
	},
	{
		name: 'transparent',
		spec: ['transition.intro.local.transparent', 'transition.svelte-element.toggle'],
		description: 'A render tag, a dynamic component and a <svelte:element> play the local intros of the elements directly in their new content, at the top level and in an if block that exists, but not when an if block creates them',
		vars: [[1], [1], [1], [1], [], [1], [2], [1], [], [], []],
		prog: [...transparent(1), iff(4, transparent(5)), blk('each', 0, [transparent(8)])],
		runs: ON,
		ops: [
			end,
			write([1, [2]], [2, [2]], [3, []]), end,
			write([3, [2]], [4, [1]]), end,
			write([5, [2]], [6, [1]], [7, []]), end,
			write([7, [1]], [8, [1]], [9, [1]], [10, [1]]), end,
			write([1, []], [2, []], [5, []]), end,
			write([1, [1]], [2, [1]], [5, [1]]), end
		]
	},
	{
		name: 'transparent-nested',
		spec: ['transition.intro.local.transparent', 'transition.intro.local'],
		description: 'A construct that is not a scoping block, in another one: its content is directly in the unit of the enclosing if block',
		vars: [[], [1], [1], [1]],
		prog: [iff(0, [el('in', [blk('render', 1, [[], [blk('comp', 2, [[], [blk('dyn', 3, [[el('both', pair())]])], pair()])], pair()])])])],
		runs: ON,
		ops: [write([0, [1]]), end, write([2, [2]]), end, write([2, [1]]), end, write([1, [2]]), end, write([1, [1]]), end, write([3, []]), end, write([3, [2]]), end]
	},
	{
		name: 'svelte-element-replace',
		spec: ['transition.svelte-element.replace', 'transition.intro.after-mount'],
		description: 'A new tag name replaces the element at once: no outro and no intro of the element and its content plays, local or global, at any depth; an if block in the new element that changes later plays its intros',
		vars: [[1], [1], [1], [1]],
		prog: [
			blk('dyn', 0, [[el('both', [el('both!'), iff(1, [el('both!'), el('both')]), wrap('comp', [el('in out')])])]]),
			iff(2, [blk('dyn', 3, [[el('in! out!', [blk('each', 1, [[el('both!')]])])]])])
		],
		runs: ON,
		ops: [end, write([0, [2]]), write([0, [3]], [3, [2]]), write([1, []]), end, write([1, [1]]), end, write([3, [1]], [0, [1]], [1, []]), write([1, [1]])]
	},
	{
		name: 'svelte-element-toggle',
		spec: ['transition.svelte-element.toggle', 'transition.intro.global', 'transition.intro.local'],
		description: 'A nullish tag removes the element after the outros of TransitionsOf the element, at once without one, and keeps it until the last outro has finished; a tag plays the intros of the elements directly in the new element and the global ones',
		vars: [[1], [1], [1], [1], [1]],
		prog: [
			blk('dyn', 0, [[el('both', [el('both', [], true), iff(3, [el('both'), el('both!')])], true)]]),
			blk('dyn', 1, [[el('in!', [iff(3, [el('both')])])]]),
			iff(4, [blk('dyn', 2, [[el('', [el('out', [], true), el('in!')])]])])
		],
		runs: ON,
		ops: [end, write([0, []], [1, []], [2, []]), { ends: 'short' }, end, write([0, [2]], [1, [2]], [2, [2]]), end, write([4, []]), { ends: 'short' }, write([4, [1]]), end, write([2, []]), end]
	},
	...['script', 'template'].map((how) => /** @type {Scenario} */ ({
		name: `async-${how}`,
		spec: ['transition.intro.async', ...OPTION],
		description: `The elements of a component that is shown after ${how === 'script' ? 'a top-level await of its script' : 'an await expression of its template'} has settled play their intros for the value of the option at the call of mount or hydrate; later updates play them whatever the option`,
		vars: [[], [1], [], [1]],
		prog: [blk('later', 0, [[], [...pair(), iff(1, pair()), iff(2, pair()), blk('render', 3, [[], pair(), pair()])]], { how: /** @type {any} */ (how) })],
		runs: ALL,
		ops: [write([0, [1]]), end, write([2, [1]], [3, [2]]), end, write([1, []]), end, write([1, [1]]), end]
	})),
	{
		name: 'async-boundary',
		spec: ['transition.intro.async', 'transition.intro.mount-option', 'transition.intro.after-mount'],
		description: 'The pending snippet of a boundary and the content that is shown when the promise has settled play their intros for the value of the option of mount, except for content of a block that an update adds before the promise settles, which plays its intros when it is shown',
		vars: [[], [1], [], [1]],
		prog: [...pair(), blk('later', 0, [[el('both'), el('in!')], [...pair(), iff(1, pair()), iff(2, pair())]], { how: 'boundary' }), iff(3, pair())],
		runs: ALL.filter((r) => r.api === 'mount'),
		ops: [end, write([2, [1]]), end, write([0, [1]]), end, write([1, []]), end, write([1, [1]], [3, []]), end]
	},
	{
		name: 'async-blocks',
		spec: ['transition.intro.async', 'transition.intro.global', 'transition.intro.local', 'transition.intro.local.transparent'],
		description: 'Blocks whose expressions wait for a promise are created when it has settled: with the option true their global intros play then, and not the local ones, which play when the block changes later; a <svelte:element> plays both',
		vars: [[], [1], [1], [1, 2], [1], [1]],
		prog: [blk('later', 0, [[], [...pair(), wait(iff(1, pair())), wait(blk('key', 2, [pair()])), wait(blk('each', 3, [pair(), pair()], { else: true })), iff(5, [wait(iff(1, pair()))]), wait(blk('dyn', 4, [[el('in', pair())]]))]], { how: 'template' })],
		runs: ON,
		ops: [write([0, [1]]), end, write([1, []], [2, [2]]), end, write([1, [1]], [3, [2, 3]]), end, write([4, []]), end, write([4, [2]]), end]
	},
	{
		name: 'async-blocks-boundary',
		spec: ['transition.intro.async', 'transition.intro.global', 'transition.intro.local'],
		description: 'As async-blocks, in a boundary with a pending snippet',
		vars: [[], [1], [1]],
		prog: [blk('later', 0, [[el('')], [...pair(), wait(iff(1, pair())), wait(blk('key', 2, [pair()]))]], { how: 'boundary' })],
		runs: [{ api: 'mount' }, { api: 'mount', intro: true }],
		ops: [write([0, [1]]), end, write([1, []], [2, [2]]), end, write([1, [1]]), end]
	},
	...[
		{ name: 'if', block: () => iff(1, pair()) },
		{ name: 'key', block: () => blk('key', 1, [pair()]) },
		{ name: 'each', block: () => blk('each', 1, [pair()]) }
	].map(({ name, block }) => /** @type {Scenario} */ ({
		name: `defect-async-${name}`,
		spec: ['transition.intro.async', 'transition.intro.mount-option', 'transition.intro.hydrate-option'],
		description: `With the option false no intro plays in an {#${name}} block whose expression waits for a promise; later updates play them`,
		vars: [[], [1]],
		prog: [blk('later', 0, [[], [...pair(), wait(block())]], { how: 'template' })],
		runs: OFF,
		ops: [write([0, [1]]), end, write([1, [2]]), end, write([1, [1]]), end]
	})),
	{
		name: 'svelte-element-replace-leaving',
		spec: ['transition.svelte-element.replace', 'transition.svelte-element.reselect'],
		description: 'A new tag name for which an element is still being removed: the element with the previous name is destroyed at once without an outro, and the one that was being removed stays and plays its intros again',
		vars: [[1], [1]],
		prog: [blk('dyn', 0, [[el('both', [el('both!'), iff(1, [el('both')]), el('in')])]])],
		runs: ON,
		ops: [end, write([0, []]), write([0, [2]]), write([0, [1]]), end, write([0, []]), write([0, [3]]), write([0, [1]]), write([0, [3]]), end, write([0, []]), end]
	}
];

// ---- random scenarios ----------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let a = seed;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
/** @param {number} seed @param {boolean} dyn whether it has `<svelte:element>`s, for the option true only @returns {Scenario} */
function random(seed, dyn) {
	const r = rng(seed);
	const n = (/** @type {number} */ k) => Math.floor(r() * k);
	const DIRS = ['in', 'in!', 'both', 'both!', 'out', 'out!', 'in out', 'in! out', ''];
	// v0, v1: if blocks; v2: key blocks; v3: each blocks; v4: render tags; v5: components; v6: tags
	/** @param {number} depth @returns {Node_[]} */
	const nodes = (depth) =>
		Array.from({ length: 1 + n(2) }, () => {
			const inner = () => (depth === 0 ? [el(DIRS[n(9)])] : nodes(depth - 1));
			if (depth === 0) return el(DIRS[n(9)]);
			switch (n(dyn ? 9 : 7)) {
				case 0: return el(DIRS[n(9)], inner());
				case 1: return blk('if', n(2), [inner(), inner()], { else: true });
				case 2: return blk('key', 2, [inner()]);
				case 3: return blk('each', 3, [inner(), inner()], { else: true });
				case 4: return blk('render', 4, [[], inner(), inner()]);
				case 5: return blk('comp', 5, [[], inner(), inner()]);
				case 6: return wrap(/** @type {const} */ (['comp', 'boundary', 'snippet'])[n(3)], inner());
				default: return blk('dyn', 6, [[el(DIRS[n(9)], inner())]]);
			}
		});
	const prog = [iff(0, nodes(2)), ...nodes(2), blk('render', 4, [[], nodes(1), nodes(2)])];
	const value = (/** @type {number} */ v) => (v === 3 ? [[], [1], [1, 2], [2, 3], [3, 1]][n(5)] : v === 2 ? [1 + n(3)] : [[], [1], v < 2 ? [1] : [2]][n(3)]);
	/** @type {Op[]} */
	const ops = [end];
	for (let i = 0; i < 9; i++) ops.push(write(.../** @type {[number, number[]][]} */ ([...new Set([n(7), n(7)])].map((v) => [v, value(v)]))), end);
	return {
		name: `random-${seed}`,
		spec: [...LOCAL, 'transition.intro.local.transparent', ...(dyn ? ['transition.svelte-element.replace', 'transition.svelte-element.toggle'] : OPTION)],
		description: 'A random template and random updates',
		vars: [0, 1, 2, 3, 4, 5, 6].map(value),
		prog,
		runs: dyn ? ON : ALL,
		ops
	};
}
const RANDOM = 6;

// ---- the tests -----------------------------------------------------------------------------------
const scenarios = [...SCENARIOS, ...Array.from({ length: RANDOM }, (_, i) => random(i + 1, i % 2 === 1))];
const inputs = scenarios.flatMap((s) =>
	s.runs.map((r) => ({
		prog: model(s.prog),
		env: s.vars.map((v, i) => [i, v]),
		hydrate: r.api === 'hydrate',
		...('intro' in r ? { intro: r.intro } : {}),
		ops: s.ops.map((o) => ('ends' in o ? { ends: o.ends === 'all' ? true : shorts(s.prog) } : o))
	}))
);
const outs = JSON.parse(execFileSync(BIN, ['transition-intros'], { input: js(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
let at = 0;
for (const s of scenarios) {
	const runs = s.runs.map((r) => {
		const o = outs[at++];
		if (!o.ops) throw new Error(`${s.name}: ${js(o)}`);
		// the server-rendered elements are in the document while the hydrated component waits for its promise
		const adopted = r.api === 'hydrate' && 'how' in s.prog[0];
		const steps = o.ops.map((/** @type {any} */ x, /** @type {number} */ i) => `\t\t\t${js({ ...(i ? s.ops[i - 1] : {}), starts: x.starts.sort(), ...(adopted && i === 0 ? {} : { present: x.present.sort() }) })}`);
		return `\t{\n\t\tapi: '${r.api}',${'intro' in r ? ` options: { intro: ${r.intro} },` : ''}\n\t\tsteps: [\n${steps.join(',\n')}\n\t\t]\n\t}`;
	});
	const { async: async_, ...src } = /** @type {any} */ (sources(s));
	for (const [f, text] of Object.entries(src)) files.set(`${s.name}/${f}`, /** @type {string} */ (text));
	const modes = [...new Set(s.runs.map((r) => (r.api === 'mount' ? 'client' : 'hydrate')))];
	files.set(
		`${s.name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-08.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions08.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** Calls of \`mount\` and \`hydrate\`, and for the call and each operation the transitions that start and the elements
 *  that are in the document afterwards${s.prog.some((n) => 'how' in n) ? ' (left out while a hydrated component waits for its promise: its elements are those of the server)' : ''}.
 *  @type {any[]} */
const runs = [
${runs.join(',\n')}
];

export default defineTest({
	spec: ${js([...new Set(s.spec)])},
	description: ${js(`${s.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${js(modes)},
${async_ ? '\tcompileOptions: { experimental: { async: true } },\n' : ''}
	async test({ target, document, module: _, instance, assert, flushSync, raf, mode }) {
		const { api } = instance;
		const html = target.innerHTML;
		let now = 0;
		for (const run of runs) {
			if ((run.api === 'hydrate') !== (mode === 'hydrate')) continue;
			const div = document.createElement('div');
			if (mode === 'hydrate') div.innerHTML = html;
			document.body.append(div);
			const g = new api.State();
			let app;
			for (const [i, step] of run.steps.entries()) {
				if (i === 0) app = api[run.api](api.Self, { target: div, props: { g }, ...run.options });
				else if (step.flush) g.write(step.flush);
				else raf.tick((now += step.ends === 'short' ? 100 : 5000));
				flushSync();
				${async_ || s.vars.some((v, i) => js(s.prog).includes(`"blk":"await","x":${i}`)) ? 'await new Promise((r) => setTimeout(r));\n\t\t\t\tflushSync();' : ''}
				const at = \`\${run.api} \${JSON.stringify(run.options ?? {})} step \${i}: \`;
				assert.deepEqual(g.starts.splice(0).sort(), step.starts, at + 'transitions that start');
				${s.prog.some((n) => 'how' in n) ? 'if (step.present) ' : ''}assert.deepEqual([...div.querySelectorAll('[data-l]')].map((/** @type {any} */ e) => e.dataset.l).sort(), step.present, at + 'elements');
			}
			await api.unmount(app);
			div.remove();
		}
	}
});
`.replace(/\n\t\t\t\t\n/, '\n').replace(' module: _,', '')
	);
}

// ---- write or check ------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/')).filter((f) => !f.split('/').includes('_output'));
const stale = present.filter((f) => !files.has(f));
if (check) {
	const wrong = [...files].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
	for (const f of [...wrong, ...stale]) console.error(`out of date: ${KEY}/${f}`);
	if (wrong.length || stale.length) process.exit(1);
} else {
	for (const f of stale) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests${check ? ' are up to date' : ''}`);
