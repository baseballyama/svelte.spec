#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-10) for the animations of the items
 * of a keyed each block and the fixing of its removed items, from the Lean model: `svelte-model
 * animate-items` (formal/lean/SvelteRender/Pkg13Transitions10*.lean).
 *
 * A scenario is an each block whose items have one element with an `animate:` directive, transition
 * directives and inline styles; operations: flushes that set the keys and the state that the directive
 * reads, animation frames some milliseconds later, animations that user code starts or cancels, and inline
 * styles that user code sets. The tests install the layout of the model (`host` in
 * Pkg13Transitions10Command.lean) as getBoundingClientRect() and getComputedStyle(): rows in the order of
 * the collection without the positioned items; removed items are below them, and move by `drop` when they are taken out
 * of the flow; `share` makes the items share a width or a height, so that a removal changes the others, and
 * of the first item only the side that `share` names. An animation
 * with a `css` function moves its element, so that a rectangle that is measured before the animation is
 * aborted differs. Every duration is a power of 2, so that the progress is an exact number.
 *
 * After the mount and each operation the test compares the calls of the animation function (sorted: their
 * order is implementation-defined) with their parameters, rectangles and the document at the call, the
 * transition events (sorted), and for each item its inline position, width, height and transform, the
 * progress with which the styles of its animation apply, and the last progress that its `tick` function
 * got since the last call of the animation function (whether `tick` is called with 0 in the frame in which
 * a run starts is left open). A `deferred` animation function returns a function that returns the configuration
 * (sec-transition-deferred), which plays in the same way.
 * The styles have the progress as `opacity`; the functions with another easing have no `css` function,
 * because the number of keyframes is implementation-defined (sec-transitionkeyframes). A second argument of
 * `css` or `tick` that is not 1 - t gives another number.
 *
 * Left out, because the implementation has a known defect: the size or the position of a removed item that
 * depends on the other items that the same update removes (sec-annex-f-animate-fix-several), and an item
 * that is not fixed when it is removed and whose inline styles were set after it was fixed and
 * selected again (the reference then restores the older styles).
 * RANDOM_SEEDS gives the number of random scenarios (default 8).
 *
 * Families: hand-written scenarios (SCENARIOS) and random-*.
 *
 *   node tools/lean-packages/13-transitions-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();
const js = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * `par` is whether the directive has a parameters expression; `svelte` puts the directives on a
 * `<svelte:element>`; `init` gives the inline styles [position, width, height, transform] of the element of a key.
 * @typedef {{ in?: boolean, out?: boolean, delay?: number, dur?: number }} Dir
 * @typedef {{ delay?: number, dur?: number, css?: boolean, tick?: boolean, square?: boolean, deferred?: boolean }} Anim
 * @typedef {[string, string, string, string]} Inline
 * @typedef {{ keys: number[], env: [number, number], late?: [number, number] } | { frame: number } | { user: number, on: boolean } | { style: number, inline: Inline }} Op
 * @typedef {{ name: string, spec: string[], description: string, dirs?: Dir[], anims: Anim[], par?: boolean, svelte?: boolean, init?: [number, Inline][], share?: 'left' | 'right' | 'top' | 'bottom', drop?: [number, [number, number]][], keys: number[], ops: Op[] }} Scenario
 */

// ---- the component -------------------------------------------------------------------------------
/** @param {Scenario} s */
function component(s) {
	const dirs = (s.dirs ?? []).map((d) => `${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:play={{ delay: ${d.delay ?? 0}, duration: ${d.dur ?? 0} }}`);
	const attributes = [
		'data-key={key}',
		...(s.init ? ['style={styles[key]}'] : []),
		...dirs,
		`animate:g.fn${s.par ? '={g.par(key)}' : ''}`,
		...['introstart', 'introend', 'outrostart', 'outroend'].map((e) => `on${e}={g.event}`)
	].join('\n\t\t\t');
	const [open, close] = s.svelte ? [`svelte:element\n\t\t\tthis={'li'}`, 'svelte:element'] : ['li', 'li'];
	const styles = (s.init ?? []).map(([k, v]) => `\t\t${k}: ${js(['position', 'width', 'height', 'transform'].flatMap((p, i) => (v[i] ? [`${p}: ${v[i]}`] : [])).join('; '))}`);
	return `<script>
	import { State${dirs.length ? ', play' : ''} } from './trace.svelte.js';

	export const g = new State();
${styles.length ? `\n\t/** @type {Record<number, string>} */\n\tconst styles = {\n${styles.join(',\n')}\n\t};\n` : ''}
	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<${open}
			${attributes}
		>{key}</${close}>
	{/each}
</ul>
`;
}

/** @param {Scenario} s */
function trace(s) {
	const drop = Object.fromEntries(s.drop ?? []);
	return `/** The configurations of the transition directives. @param {any} _ @param {{ delay: number, duration: number }} options */
export const play = (_, options) => options;

/** The animation functions. @type {any[]} */
const functions = ${js(s.anims)};

const out_of_flow = (/** @type {any} */ el) => ['absolute', 'fixed'].includes(el.style.position);
const key_of = (/** @type {any} */ el) => Number(el.dataset.key);

/** How far a removed item moves to the right and down when it is taken out of the flow. @type {Record<number, [number, number]>} */
const drop = ${js(drop)};

export class State {
	keys = $state.raw(${js(s.keys)});
	env = $state.raw([0, 0]);

	/** The keys that the last flush has set. */
	target = this.keys;
	/** What an effect of the flush writes to \`env\`. @type {number[] | undefined} */
	late;
	/** @type {string[]} */
	calls = [];
	/** @type {string[]} */
	events = [];
	/** The animations of user code. @type {Map<number, any>} */
	user = new Map();

	/** @param {{ keys: number[], env: number[], late?: number[] }} values */
	write({ keys, env, late }) {
		this.target = keys;
		this.keys = keys;
		this.env = env;
		this.late = late;
	}

	effect() {
		this.keys;
		if (this.late) this.env = this.late;
		this.late = undefined;
	}

	event = (/** @type {any} */ e) => {
		this.events.push(\`\${key_of(e.target)} \${e.type}\`);
	};

	/** The parameters. @param {number} key */
	par(key) {
		return 10 * this.env[1] + key;
	}

	/** The animation function. @returns {any} */
	get fn() {
		const n = this.env[0];
		return (/** @type {any} */ node, /** @type {any} */ { from, to }, /** @type {any} */ p) => {
			const text = (/** @type {any} */ r) => [r.left, r.right, r.top, r.bottom].join(',');
			const items = [...node.parentNode.children].filter((el) => !el.inert).map(key_of);
			node.progress = undefined;
			this.calls.push(\`\${key_of(node)}: f\${n} \${p} \${text(from)} -> \${text(to)} in [\${items.join(', ')}]\`);
			const { delay, dur, css, tick, square, deferred } = functions[n];
			const config = {
				...(delay === undefined ? {} : { delay }),
				...(dur === undefined ? {} : { duration: dur * ((p ?? 0) % 2 === 1 ? 2 : 1) * (to.top < from.top ? 4 : 1) }),
				...(square ? { easing: (/** @type {number} */ t) => t * t } : {}),
				...(css ? { css: (/** @type {number} */ t, /** @type {number} */ u) => \`margin-left: 1px; opacity: \${u === 1 - t ? t : 7}\` } : {}),
				...(tick ? { tick: (/** @type {number} */ t, /** @type {number} */ u) => (node.progress = u === 1 - t ? t * 65536 : -7) } : {})
			};
			// a deferred configuration, which is called with the direction of an intro
			return deferred ? (/** @type {any} */ { direction }) => (direction === 'in' ? config : {}) : config;
		};
	}

	/** The number of items in the flow. @param {any} el @param {(el: any) => boolean} shown */
	count = (el, shown) => [...el.parentNode.children].filter((x) => shown(x) && !out_of_flow(x)).length;

	/** getBoundingClientRect() @param {any} el */
	rect(el) {
		// the styles of the animation move the element
		let left = el.style.marginLeft === '1px' ? 100 : 0;
		let top = 0;
		let width = 100;
		let height = 10;
		const shown = (/** @type {any} */ x) => !x.inert;
		if (this.target.includes(key_of(el))) {
			for (const x of el.parentNode.children) {
				if (x === el) break;
				if (shown(x) && !out_of_flow(x)) top += 10;
			}
${s.share ? `\t\t\tconst size = 120 / Math.max(1, this.count(el, shown));\n${{ right: '\t\t\twidth = size;\n', left: '\t\t\twidth = size;\n\t\t\tleft += 120 - size;\n', bottom: '\t\t\theight = size;\n', top: '\t\t\theight = size;\n\t\t\ttop += 120 - size;\n' }[s.share]}` : ''}		} else {
			// an item that is being removed
			const [x, y] = (el.style.position === 'absolute' && drop[key_of(el)]) || [0, 0];
			left += x;
			top = 300 + this.count(el, (el) => this.target.includes(key_of(el))) + y;
		}
		return { left, top, width, height, right: left + width, bottom: top + height, x: left, y: top };
	}

	/** getComputedStyle() @param {any} el */
	computed(el) {
		const key = key_of(el);
		const count = this.count(el, (x) => this.target.includes(key_of(x)));
		return {
			position: el.style.position || 'static',
			width: el.style.width || \`\${30 + key + 100 * count}px\`,
			height: el.style.height || \`\${10 + key}px\`
		};
	}

	/** Starts or cancels an animation of user code. @param {number} key @param {any} el @param {boolean} on */
	animate(key, el, on) {
		if (on) this.user.set(key, el.animate([], { duration: 1e6 }));
		else this.user.get(key).cancel();
	}
}
`;
}

// ---- scenarios -----------------------------------------------------------------------------------
/** A flush. @param {number[]} keys @param {[number, number]} [env] @param {[number, number]} [late] @returns {Op} */
const set = (keys, env = [0, 0], late) => ({ keys, env, ...(late ? { late } : {}) });
/** @param {number} ms @returns {Op} */
const frame = (ms) => ({ frame: ms });
/** @param {number} key @param {boolean} on @returns {Op} */
const user = (key, on) => ({ user: key, on });
/** @param {number} key @param {Partial<{ position: string, width: string, height: string, transform: string }>} v @returns {Op} */
const style = (key, v) => ({ style: key, inline: inl(v) });
/** @param {Partial<{ position: string, width: string, height: string, transform: string }>} v @returns {Inline} */
const inl = ({ position = '', width = '', height = '', transform = '' }) => [position, width, height, transform];
const end = frame(2048);
const R = (/** @type {string[]} */ ...names) => names.map((n) => `animate.${n}`);
const full = { dur: 64, css: true, tick: true };
const out = { out: true, dur: 128 };
const both = { in: true, out: true, dur: 128 };

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'run',
		spec: R('run', 'run.unchanged', 'no-events'),
		description: 'The animation function is called for exactly the items that existed, stay and have another rectangle, with the rectangles from before and after the update; not for new, removed and unmoved items',
		anims: [full],
		keys: [1, 2, 3, 4],
		ops: [set([1, 2, 4, 3]), end, set([1, 2, 3, 4, 5]), end, set([1, 2, 3, 4, 5]), set([6, 2, 3, 4]), set([2, 7, 3, 4]), end, set([4, 3, 7, 2]), end, set([]), set([1, 2]), end]
	},
	.../** @type {const} */ (['left', 'right', 'top', 'bottom']).map((share) => ({
		name: `run-${share}`,
		spec: R('run', 'run.unchanged'),
		description: `An item of whose rectangle only the ${share} changed is animated: when an item is added or removed, the others share the ${share === 'left' || share === 'right' ? 'width' : 'height'}`,
		anims: [full],
		share,
		keys: [1, 2, 3],
		ops: [set([1, 2]), end, set([1, 2, 4, 5]), end, set([1, 5, 2, 4]), end, set([1]), end, set([2]), end]
	})),
	{
		name: 'params',
		spec: R('params', 'run'),
		description: 'The function reference and the parameters expression are evaluated when the animation starts: with the state that the flush writes, also for another state than that of the last animation, and with what an effect of the flush writes',
		anims: [full, { ...full, dur: 32 }, { ...full, dur: 128, delay: 32 }],
		par: true,
		keys: [1, 2, 3],
		ops: [set([3, 2, 1], [1, 2]), frame(16), set([3, 2, 1], [2, 5]), set([1, 3, 2], [2, 7]), end, set([2, 1, 3], [0, 1], [1, 4]), end, set([1, 2, 3], [0, 3], [2, 6]), end]
	},
	{
		name: 'params-undefined',
		spec: R('params'),
		description: 'Without a value the third argument is undefined; the function reference is evaluated when the animation starts',
		anims: [full, { ...full, dur: 32 }],
		svelte: true,
		keys: [1, 2, 3],
		ops: [set([2, 1, 3], [1, 2]), end, set([3, 2, 1], [1, 3], [0, 3]), end]
	},
	{
		name: 'play',
		spec: R('play', 'no-events'),
		description: 'An animation plays from 0 to 1 over its duration after its delay, with its easing, css and tick functions, from the first frame after the delay; its styles apply from the flush on and are removed when it finishes; without a delay and a duration it finishes at once; a deferred configuration plays in the same way',
		anims: [full, { ...full, delay: 32 }, { dur: 64, tick: true, square: true }, { delay: 16, css: true, tick: true }, { css: true, tick: true }, { dur: 32, css: true }, { delay: 16, dur: 64, tick: true }, { ...full, delay: 32, deferred: true }, { css: true, tick: true, deferred: true }],
		keys: [1, 2],
		ops: [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap((f) => [set(f % 2 ? [1, 2] : [2, 1], [f, 0]), frame(16), frame(8), frame(12), frame(28), frame(4), frame(48), end])
	},
	{
		name: 'abort',
		spec: R('abort', 'run'),
		description: 'A running or waiting animation is aborted before the new rectangle is measured, also when the update does not change the rectangle that the item had without the animation; the new one starts from 0',
		anims: [full, { ...full, delay: 32 }],
		keys: [1, 2, 3],
		ops: [set([2, 1, 3]), frame(16), set([1, 2, 3]), frame(32), set([1, 2, 3]), frame(16), set([3, 2, 1], [1, 0]), frame(16), set([3, 1, 2], [1, 0]), frame(24), frame(16), set([1, 2]), frame(8), end]
	},
	{
		name: 'abort-unchanged',
		spec: R('abort', 'run.unchanged'),
		description: 'An animation without styles that still plays is aborted by an update that does not change the rectangle, without a call of the animation function: tick is not called again',
		anims: [{ dur: 64, tick: true }, { dur: 64, delay: 32, tick: true }],
		keys: [1, 2, 3],
		ops: [set([2, 1, 3]), frame(16), set([2, 1, 3]), frame(16), end, set([3, 2, 1], [1, 0]), set([3, 2, 1]), end]
	},
	{
		name: 'events',
		spec: R('no-events', 'run', 'play'),
		description: 'The transition events are those of the transitions of the elements; the animations, which run at other times, dispatch none',
		dirs: [both],
		anims: [full, { ...full, dur: 32, delay: 16 }],
		keys: [1, 2, 3],
		ops: [set([3, 2, 1, 4]), frame(32), frame(32), frame(32), set([4, 1, 2], [1, 0]), frame(16), frame(32), frame(32), end, set([1, 4]), frame(32), set([1, 2, 4]), frame(96), end]
	},
	{
		name: 'resumed',
		spec: R('run.resumed', 'run', 'unfix'),
		description: 'Items whose removal had started and that are selected again are not animated, although their rectangles change; the items that were not being removed are; in the next update they are animated again',
		dirs: [out, { in: true, dur: 64 }],
		anims: [full],
		keys: [1, 2, 3, 4],
		ops: [set([3, 4]), frame(32), set([4, 2, 3, 1]), frame(32), set([1, 3, 2, 4]), end, set([]), frame(16), set([4, 3]), frame(16), set([3, 4, 1]), end]
	},
	{
		name: 'fix',
		spec: R('fix', 'unfix'),
		description: 'A removed item gets the inline position absolute and its computed width and height, and a translation to its old place, appended to its inline transform, unless it did not move; selected again, it gets its inline styles back',
		dirs: [out],
		anims: [full],
		init: [
			[2, inl({ position: 'relative', width: '77px' })],
			[3, inl({ transform: 'rotate(3deg)' })],
			[4, inl({ height: '5px', transform: 'scale(2) rotate(3deg)' })],
			[6, inl({ position: 'sticky', transform: 'rotate(3deg)' })]
		],
		drop: [[1, [8, 0]], [2, [0, 4]], [3, [6, 12]], [4, [0, 0]], [6, [0, 9]]],
		keys: [1, 2, 3, 4, 5, 6, 7],
		ops: [end, set([7]), frame(32), set([6, 5, 4, 3, 2, 1, 7]), end, set([8, 1, 3, 5]), frame(32), set([6, 8, 2, 1, 3, 5]), set([4, 1]), frame(32), set([1, 2, 3]), end]
	},
	{
		name: 'fix-positioned',
		spec: R('fix.positioned', 'fix', 'unfix'),
		description: 'A removed item whose computed position is absolute or fixed keeps its inline styles, also when the same update fixes another item, and when it is selected again',
		dirs: [out],
		anims: [full],
		init: [
			[1, inl({ position: 'absolute', width: '7px', transform: 'rotate(3deg)' })],
			[2, inl({ position: 'fixed', height: '8px' })],
			[3, inl({ position: 'relative' })]
		],
		drop: [[1, [8, 4]], [2, [8, 4]], [3, [8, 0]], [4, [8, 4]]],
		keys: [1, 2, 3, 4, 5],
		ops: [end, set([5]), frame(32), set([5, 1, 2, 3, 4]), end, style(5, { position: 'fixed', transform: 'scale(2)' }), set([4, 1]), frame(32), set([4, 5, 1]), end, set([4]), end]
	},
	{
		name: 'fix-animated',
		spec: R('fix', 'unfix'),
		description: 'An item with an animation that getAnimations() returns when it is removed is not fixed: one of user code, a running animation of the directive, or a running intro; without them it is',
		dirs: [{ in: true, dur: 256 }, out],
		anims: [full],
		drop: [[1, [8, 0]], [2, [8, 4]], [3, [0, 8]], [4, [8, 4]], [5, [8, 4]]],
		keys: [1, 2, 3, 4],
		ops: [user(1, true), set([2, 3, 4]), frame(32), user(1, false), set([1, 2, 3, 4]), end, set([1, 2, 3]), frame(16), set([1, 2, 3, 5]), frame(128), set([1, 2, 3]), end, set([3, 2, 1]), frame(16), set([2]), end, set([]), end]
	},
	{
		name: 'unfix-previous',
		spec: R('unfix', 'fix'),
		description: 'Each time that an item is selected again, it gets the inline styles that it had before that removal, also when user code has set them since the removal before',
		dirs: [out],
		anims: [full],
		drop: [[1, [8, 0]]],
		init: [[1, inl({ width: '50px' })]],
		keys: [1, 2, 3],
		ops: [end, set([3]), frame(16), set([1, 2, 3]), end, style(1, { height: '9px', transform: 'scale(3)' }), style(2, { width: '1px', position: 'relative' }), set([3]), frame(16), set([3, 4]), frame(16), set([3, 2, 1]), end, set([3]), set([1, 2, 3]), set([2]), set([2, 1]), end]
	}
];

// ---- random scenarios ----------------------------------------------------------------------------
const RANDOM = Number(process.env.RANDOM_SEEDS ?? 8);
/** @param {number} seed @returns {Scenario} */
function random(seed) {
	let state = seed * 7919 + 17;
	const below = (/** @type {number} */ n) => {
		state = (Math.imul(state, 1103515245) + 12345) & 0x7fffffff;
		return (state >>> 8) % n;
	};
	const pick = (/** @type {any[]} */ xs) => xs[below(xs.length)];
	const keys = () => {
		const xs = [1, 2, 3, 4, 5, 6].filter(() => below(3) > 0);
		return xs.map((x) => /** @type {[number, number]} */ ([below(3) ? x : below(6), x])).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
	};
	const styles = () => inl({ position: pick(['', '', '', 'relative', 'absolute', 'fixed']), width: pick(['', '44px']), height: pick(['', '6px']), transform: pick(['', 'scale(2)', 'rotate(3deg)']) });
	const env = () => /** @type {[number, number]} */ ([below(3), below(8)]);
	let list = keys();
	const s = {
		name: `random-${seed}`,
		spec: R('run', 'run.unchanged', 'run.resumed', 'params', 'play', 'no-events', 'abort', 'fix', 'fix.positioned', 'unfix'),
		description: 'Random flushes, frames and user animations',
		dirs: pick([[out], [both], [{ in: true, dur: 64 }, out], [{ ...out, delay: 32 }], [{ in: true, dur: 64 }]]),
		anims: [full, { ...full, delay: 32, deferred: true }, { dur: 32, tick: true, square: true }],
		par: below(3) > 0,
		svelte: below(4) === 0,
		init: [1, 2, 3, 4, 5, 6].map((k) => /** @type {[number, Inline]} */ ([k, styles()])),
		drop: [1, 2, 3, 4, 5, 6].map((k) => /** @type {[number, [number, number]]} */ ([k, [below(3) * k, below(3) * k]])),
		share: below(3) === 0 ? pick(['left', 'right', 'top', 'bottom']) : undefined,
		keys: list,
		/** @type {Op[]} */
		ops: []
	};
	const playing = new Set();
	for (let i = 0; i < 14; i++) {
		const kind = below(8);
		if (kind < 4) {
			const kept = list.filter(() => below(4) > 0);
			list = below(2) ? keys() : [...kept.slice(1), ...kept.slice(0, 1)];
			s.ops.push(set(list, env(), below(3) ? undefined : env()));
		} else if (kind === 4 && list.length) {
			const k = pick(list);
			// cancelled as long as the item is there
			if (playing.size === 0) {
				playing.add(k);
				s.ops.push(user(k, true), set((list = list.filter((x) => x !== k)), env()), user(k, false));
				playing.delete(k);
			}
		} else s.ops.push(frame(pick([8, 16, 32, 64, 128])));
	}
	s.ops.push(end);
	return s;
}

// ---- the tests -----------------------------------------------------------------------------------
const scenarios = [...SCENARIOS, ...Array.from({ length: RANDOM }, (_, i) => random(i + 1))];
const inputs = scenarios.map((s) => {
	let now = 0;
	return { ...s, ops: s.ops.map((o) => ('frame' in o ? { frame: (now += o.frame) } : o)) };
});
const outs = JSON.parse(execFileSync(BIN, ['animate-items'], { input: js(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
scenarios.forEach((s, at) => {
	const o = outs[at];
	if (!o.ops) throw new Error(`${s.name}: ${js(o)}`);
	const steps = o.ops.map((/** @type {any} */ { calls, events, items }, /** @type {number} */ i) => `\t${js({ ...(i ? s.ops[i - 1] : {}), calls: calls.sort(), events: events.sort(), items: items.map((/** @type {any[]} */ x) => x.map((v) => (typeof v === 'string' ? v.replace(', 0px)', ')') : v))) })}`);
	files.set(`${s.name}/main.svelte`, component(s));
	files.set(`${s.name}/trace.svelte.js`, trace(s));
	files.set(
		`${s.name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-10.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions10.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The mount and the operations (keys and state written by a flush, the milliseconds until an animation frame, an animation of
 *  user code, or inline styles that user code sets), and for each the calls of the animation function (key, function, parameters, from and to
 *  as left, right, top, bottom, and the items in the document at the call), the transition events, and for each item: key, inline position, width, height, transform,
 *  the progress × 65536 with which the styles of its animation apply (-1 if they do not), and the one of the last call of tick since the last call of the animation function (-1 without a call). @type {any[]} */
const steps = [
${steps.join(',\n')}
];

export default defineTest({
	spec: ${js(s.spec)},
	description: ${js(`${s.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ target, instance, assert, flushSync, raf, window }) {
		const { g } = instance;
		const item = (/** @type {number} */ key) => target.querySelector(\`[data-key="\${key}"]\`);
		// CSSOM may leave out a vertical translation of 0
		const serialize = (/** @type {string} */ transform) => transform.replace(', 0px)', ')');
		const prototype = window.Element.prototype;
		const { getBoundingClientRect } = prototype;
		const { getComputedStyle } = globalThis;
		prototype.getBoundingClientRect = function () {
			return g.rect(this);
		};
		globalThis.getComputedStyle = (/** @type {any} */ el) => g.computed(el);
		let now = 0;
		try {
			for (const [i, step] of steps.entries()) {
				if (step.keys) g.write(step);
				else if (step.frame) raf.tick((now += step.frame));
				else if (step.user) g.animate(step.user, item(step.user), step.on);
				else if (step.style) ['position', 'width', 'height', 'transform'].forEach((p, n) => (item(step.style).style[p] = step.inline[n]));
				flushSync();
				const at = \`step \${i}: \`;
				assert.deepEqual(g.calls.splice(0).sort(), step.calls, at + 'calls of the animation function');
				assert.deepEqual(g.events.splice(0).sort(), step.events, at + 'transition events');
				const items = [...target.querySelectorAll('li')].map((/** @type {any} */ el) => {
					const { position, width, height, transform, marginLeft, opacity } = el.style;
					const styles = marginLeft === '1px' ? Math.round(Number(opacity) * 65536) : -1;
					return [Number(el.dataset.key), position, width, height, serialize(transform), styles, el.progress ?? -1];
				});
				assert.deepEqual(items.sort((a, b) => Number(a[0]) - Number(b[0])), step.items, at + 'items');
			}
		} finally {
			prototype.getBoundingClientRect = getBoundingClientRect;
			globalThis.getComputedStyle = getComputedStyle;
		}
	}
});
`
	);
});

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
	for (const d of fs.readdirSync(OUT)) if (fs.statSync(path.join(OUT, d)).isDirectory() && !walk(path.join(OUT, d)).length) fs.rmdirSync(path.join(OUT, d));
}
console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests${check ? ' are up to date' : ''}`);
