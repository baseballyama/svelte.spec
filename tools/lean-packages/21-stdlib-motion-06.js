#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-06) for the functions of
 * `svelte/transition` and `svelte/animate` used by directives (sec-transition-directive-use,
 * sec-animate-directive-use), from the Lean model of SvelteRender/Pkg21StdlibMotion06*.lean: the command
 * `svelte-model library-directives`, which runs `mount`, `flush` and `frame`, the machine that the theorems are about.
 *
 * A scenario is a list of blocks, `{#if}` or keyed `{#each}`, whose one element has transition directives and
 * `animate:flip`, and a list of steps: a flush that gives each block its keys, or an animation frame. After each step the
 * test compares the order of the shown items, the items that are being removed, and the styles of every element.
 *
 * The layout and the computed styles are those of the page of the model (Pkg21StdlibMotion06Command.lean).
 * Expected values do not depend on the number of keyframes: a step is at a keyframe of the reference and the easing is
 * the identity, or only the names of the properties are compared. A scenario whose observations depend on whether an outro
 * uses the configuration of an aborted one (implementation-defined) is an error. Pseudorandom scenarios in which the fake
 * animations of the harness differ from Web Animations (two animations of one property of an element), or in which the
 * reference does not remove an item that it must remove (a defect in a flush that selects an item again and removes
 * another one), are left out.
 *
 *   node tools/lean-packages/21-stdlib-motion-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model. RANDOM_SCENARIOS changes the number of pseudorandom scenarios,
 * for a comparison of the model with the reference that is larger than the suite.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-21-stdlib-motion-06');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const RANDOM = Number(process.env.RANDOM_SCENARIOS ?? 6);
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const out = JSON.parse(execFileSync(BIN, ['library-directives'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return out;
};

// ---- scenarios ------------------------------------------------------------------------------------
/** The functions of the user, by the numbers of Pkg21StdlibMotion06Command.lean. */
const FNS = [
	['linear', '(t) => t'],
	['reverse', '(t) => 1 - t'],
	['double', '(d) => d * 2'],
	['seven', '() => 7'],
	['fallback', '(node, params, intro) => ({ duration: 96, css: (t) => `opacity: ${intro ? t * 0.5 : t}` })'],
	['opacity', '(t) => `opacity: ${t}`'],
	['half', '(t) => `opacity: ${t * 0.5}`'],
	['at_once', '() => ({ duration: 0, css: (t) => `opacity: ${t}` })']
];
/** A function of the user. */
const fn = (/** @type {string} */ name) => ({ fn: FNS.findIndex((f) => f[0] === name) });

/**
 * `key: 'k'` in the parameters is the key of the item.
 * @typedef {Record<string, any>} Params
 * @typedef {{ d: 'in' | 'out' | 'transition', f: string | [number, 'send' | 'receive'], p?: Params }} D
 * @typedef {{ kind: 'if' | 'each', dirs: D[], flip?: Params, style?: Record<string, string>, tag?: string }} Block
 * @typedef {{ blocks: Block[], pairs?: Params[], zoom?: number, mount: number[][], steps: (number | number[][])[] }} Scenario
 */

/** A Number as `easing-double` reads it. */
function encode(/** @type {number} */ x) {
	if (Object.is(x, -0)) return '-0';
	if (x === 0 || !Number.isFinite(x)) return String(x);
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	return [x, e];
}
const value = (/** @type {any} */ v) => (typeof v === 'number' ? { num: encode(v) } : typeof v === 'string' ? { str: v } : v === undefined ? 'undefined' : v);
const props = (/** @type {Params} */ p, /** @type {number} */ k) => Object.entries(p).map(([name, v]) => [name, v === 'k' ? { num: encode(k) } : value(v)]);

const KEYS = 6;
/** The input of the command. */
function input(/** @type {Scenario} */ s, /** @type {boolean} */ reuse) {
	/** @type {any[]} */
	const objects = [];
	const par = (/** @type {Params | undefined} */ p) => Array.from({ length: KEYS }, (_, k) => objects.push(props(p ?? {}, k)) - 1);
	return {
		blocks: s.blocks.map((b) => ({
			dirs: b.dirs.map((d) => ({ in: d.d !== 'out', out: d.d !== 'in', fn: typeof d.f === 'string' ? d.f : { pair: d.f[0], receive: d.f[1] === 'receive' }, params: par(d.p) })),
			flip: b.flip ? par(b.flip) : null,
			style: b.style ?? {}
		})),
		objects,
		pairs: (s.pairs ?? []).map((p) => props(p, 0)),
		zoom: encode(s.zoom ?? 1),
		reuse,
		mount: s.mount,
		steps: s.steps.map((x) => (typeof x === 'number' ? { frame: x } : { flush: x }))
	};
}

const js = (/** @type {any} */ v) => (v === 'k' ? 'k' : v && typeof v === 'object' ? FNS[v.fn][0] : typeof v === 'string' ? `'${v}'` : String(v));
const object = (/** @type {Params} */ p) => `{ ${Object.entries(p).map(([k, v]) => `${k}: ${js(v)}`).join(', ')} }`;

/** The component of a scenario. */
function component(/** @type {Scenario} */ s) {
	const used = [...new Set(s.blocks.flatMap((b) => b.dirs.map((d) => d.f).filter((f) => typeof f === 'string')))].sort();
	if (s.pairs) used.unshift('crossfade');
	/** @type {string[]} */
	const lines = [];
	const attr = (/** @type {string} */ name, /** @type {Params | undefined} */ p) => ` ${name}${p ? `={${object(p)}}` : ''}`;
	s.blocks.forEach((b, i) => {
		const tag = b.tag ?? 'p';
		const attrs = b.dirs.map((d) => attr(`${d.d}:${typeof d.f === 'string' ? d.f : `${d.f[1]}${d.f[0]}`}`, d.p)).join('') + (b.flip ? attr('animate:flip', b.flip) : '');
		const parent = tag === 'path' ? 'svg' : 'div';
		const [open, close] = b.kind === 'if' ? ['{#if lists[' + i + '].length}{@const k = 0}', '{/if}'] : ['{#each lists[' + i + '] as k (k)}', '{/each}'];
		lines.push(`<${parent} id="b${i}">`, `\t${open}`, `\t\t<${tag} data-key={k}${attrs}></${tag}>`, `\t${close}`, `</${parent}>`);
	});
	const text = lines.join('\n');
	const pairs = (s.pairs ?? []).map((p, i) => `\tconst [send${i}, receive${i}] = crossfade(${object(p)});`);
	const fns = FNS.filter(([name]) => new RegExp(`: ${name}\\b`).test(text + pairs.join('\n'))).map(([name, code]) => `\tconst ${name} = ${code};`);
	const lists = [s.mount, ...s.steps.filter((x) => typeof x !== 'number')].map((x) => `\t\t${JSON.stringify(x)}`);
	return `<script>
${[used.length ? `\timport { ${used.join(', ')} } from 'svelte/transition';` : '', s.blocks.some((b) => b.flip) ? `\timport { flip } from 'svelte/animate';` : ''].filter(Boolean).join('\n')}

${[...fns, ...pairs].join('\n')}${fns.length || pairs.length ? '\n' : ''}	/** The keys of the blocks after each flush. */
	const all = [
${lists.join(',\n')}
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
${text}
`;
}

const HEAD = `// Generated by tools/lean-packages/21-stdlib-motion-06.js from the Lean model of the library functions in directives
// (formal/lean/SvelteRender/Pkg21StdlibMotion06*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();

/** Every property that a function of the library or the fallback sets. */
const WATCHED = ['opacity', 'transform', 'transform-origin', 'filter', 'height', 'width', 'padding-top', 'padding-left', 'min-height', 'stroke-dasharray', 'stroke-dashoffset'];

function emit(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {Scenario} */ s, random = false) {
	const [out, other] = model({ batch: [input(s, true), input(s, false)] });
	const depends = JSON.stringify(out) !== JSON.stringify(other);
	if (depends && !process.env.RANDOM_SCENARIOS) {
		if (random) return false;
		throw new Error(`${name} depends on the reuse of the configuration of an aborted outro`);
	}
	if (out.some((/** @type {any} */ o) => o.overlap)) {
		if (random) return false;
		throw new Error(`${name}: two runs set one property of an element, for which the animations of the harness are too simple`);
	}
	const leaves = (/** @type {number} */ i, /** @type {number} */ b) => (i < 0 ? [] : out[i].blocks[b].items.filter((/** @type {any} */ x) => x.leaving).map((/** @type {any} */ x) => x.key));
	/** The items of a block that the flush of step `i` selected again. */
	const back = (/** @type {number} */ i, /** @type {number} */ b) => (typeof s.steps[i - 1] === 'number' ? [] : leaves(i - 1, b).filter((/** @type {number} */ k) => out[i].blocks[b].shown.includes(k)));
	// the reference does not remove some items when a flush selects an item again and removes another one of the block
	if (random && out.some((/** @type {any} */ _, /** @type {number} */ i) => s.blocks.some((_, b) => back(i, b).length && out[i - 1].blocks[b].shown.some((/** @type {number} */ k) => !out[i].blocks[b].shown.includes(k))))) return false;
	const states = out.map((/** @type {any} */ o, /** @type {number} */ i) => {
		if (random && !o.exact) throw new Error(`${name}: step ${i} is between two keyframes`);
		// the opacity of slide is not linear in the progress: its value between two keyframes depends on their number
		const curved = s.blocks.map((b) => b.dirs.some((d) => d.f === 'slide'));
		// the reference changes the inline transform of an item that an animated block removes or selects again (fix and
		// unfix), which replaces, until the next frame, the style of the animation: the fake animations set inline styles
		const moved = (/** @type {number} */ b, /** @type {number} */ k) => i > 0 && typeof s.steps[i - 1] !== 'number' && s.blocks[b].flip && leaves(i, b).includes(k) !== leaves(i - 1, b).includes(k);
		const style = (/** @type {[string, string][]} */ l, /** @type {number} */ b, /** @type {number} */ k) =>
			Object.fromEntries(l.map(([p, v]) => [p, (curved[b] && p === 'opacity') || (p === 'transform' && moved(b, k)) ? null : v]));
		const blocks = o.blocks.map((/** @type {any} */ b, /** @type {number} */ i) => ({
			shown: b.shown,
			leaving: b.items.filter((/** @type {any} */ x) => x.leaving).map((/** @type {any} */ x) => x.key).sort(),
			styles: Object.fromEntries(b.items.filter((/** @type {any} */ x) => x.style.length).map((/** @type {any} */ x) => [(x.leaving ? 'out ' : '') + x.key, style(x.style, i, x.key)]))
		}));
		const step = i === 0 ? 'mount' : typeof s.steps[i - 1] === 'number' ? s.steps[i - 1] : 'flush';
		return `\t[${JSON.stringify(step)}, ${o.exact}, [\n${blocks.map((/** @type {any} */ b) => '\t\t' + JSON.stringify(b)).join(',\n')}\n\t]]`;
	});
	files.set(`${name}/main.svelte`, component(s));
	files.set(
		`${name}/test.js`,
		`${HEAD}
/**
 * The mount and each step (a flush, or the time of an animation frame), whether the values are compared or only the
 * names of the properties, and for each block the keys of the shown items in order, those of the items that are being
 * removed, and the styles that transitions and animations apply to the item with a key (null: not compared).
 * @type {[string | number, boolean, { shown: number[], leaving: number[], styles: Record<string, Record<string, any>> }[]][]}
 */
const steps = [
${states.join(',\n')}
];
/** The computed styles of the elements of each block. */
const computed = ${JSON.stringify(s.blocks.map((b) => b.style ?? {}))};
const animated = ${JSON.stringify(s.blocks.map((b) => !!b.flip))};
const watched = ${JSON.stringify(WATCHED)};

const camel = (/** @type {string} */ p) => p.replace(/-./g, (c) => c[1].toUpperCase());
const NUMBER = /-?(?:\\d+\\.?\\d*|\\.\\d+)(?:e[-+]?\\d+)?/g;
/** Two values with the same text and near numbers. */
function same(/** @type {string} */ a, /** @type {string} */ b) {
	const x = a.match(NUMBER) ?? [];
	const y = b.match(NUMBER) ?? [];
	const text = (/** @type {string} */ s) => s.replace(NUMBER, '#').replace(/\\s+/g, '');
	return text(a) === text(b) && x.every((n, i) => Math.abs(Number(n) - Number(y[i])) < 1e-6);
}

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + ' (generated from the Lean model; client only: styles and layout are stubbed)')},
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, raf, window }) {
		const document = window.document;
		const proto = /** @type {any} */ (window.Element.prototype);
		const block = (/** @type {Element} */ el) => Number(el.parentElement?.id.slice(1));
		const leaving = (/** @type {any} */ el) => el.inert === true || el.hasAttribute('inert');
		const rect = (/** @type {Element} */ el) => {
			const b = block(el);
			if (Number.isNaN(b)) return { left: 0, top: 0, width: 0, height: 0 };
			const i = [...(el.parentElement?.children ?? [])].filter((x) => !leaving(x)).indexOf(el);
			if (animated[b] && i >= 0) return { left: 0, top: 16 * i, width: 64 * 2 ** i, height: 16 };
			return { left: 64 * b, top: 16 * Number(el.getAttribute('data-key')), width: 32 * (b + 1), height: 16 };
		};
		/** @type {Record<string, PropertyDescriptor>} */
		const stubs = {
			getBoundingClientRect: { value() { const r = rect(this); return { ...r, x: r.left, y: r.top, right: r.left + r.width, bottom: r.top + r.height }; } },
			clientWidth: { get() { return rect(this).width; } },
			clientHeight: { get() { return rect(this).height; } },
			currentCSSZoom: { get: () => ${s.zoom ?? 1} },
			getTotalLength: { value: () => 200 }
		};
		const saved = Object.keys(stubs).map((k) => /** @type {const} */ ([k, Object.getOwnPropertyDescriptor(proto, k)]));
		const original = globalThis.getComputedStyle;
		for (const k in stubs) Object.defineProperty(proto, k, { configurable: true, ...stubs[k] });
		globalThis.getComputedStyle = window.getComputedStyle = /** @type {any} */ (
			(/** @type {Element} */ el) => new Proxy({}, { get: (_, p) => /** @type {any} */ (computed[block(el)])?.[p] ?? '' })
		);
		const probe = document.createElement('p');
		try {
			steps.forEach(([step, exact, blocks], n) => {
				if (step === 'flush') {
					target.querySelector('button')?.click();
					flushSync();
				} else if (typeof step === 'number') raf.tick(step);
				blocks.forEach((want, b) => {
					const at = \`step \${n} (\${step}), block \${b}\`;
					const items = /** @type {HTMLElement[]} */ ([...target.querySelectorAll(\`#b\${b} > *\`)]);
					const keys = (/** @type {HTMLElement[]} */ l) => l.map((el) => Number(el.getAttribute('data-key')));
					assert.deepEqual(keys(items.filter((el) => !leaving(el))), want.shown, at + ': shown items');
					assert.deepEqual(keys(items.filter(leaving)).sort(), want.leaving, at + ': items that are being removed');
					for (const el of items) {
						const id = (leaving(el) ? 'out ' : '') + el.getAttribute('data-key');
						const styles = want.styles[id] ?? {};
						for (const p of new Set([...watched, ...Object.keys(styles)])) {
							if (styles[p] === null) continue;
							const actual = el.style.getPropertyValue(p) || /** @type {any} */ (el.style)[camel(p)] || '';
							const message = \`\${at}, item \${id}, \${p}: \${JSON.stringify(actual)}, expected \${JSON.stringify(styles[p] ?? '')}\`;
							if (!(p in styles)) {
								// a removed item of an animated block is taken out of the layout with inline styles (animate.fix)
								if (!(animated[b] && leaving(el))) assert.equal(actual, '', message);
							} else if (exact) {
								probe.style.cssText = '';
								probe.style.setProperty(p, styles[p]);
								assert.ok(same(actual, probe.style.getPropertyValue(p) || styles[p]), message);
							} else assert.ok(actual !== '', message);
						}
					}
				});
			});
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(proto, k, d);
				else delete proto[k];
			}
			globalThis.getComputedStyle = window.getComputedStyle = original;
		}
	}
});
`
	);
	return true;
}

const T = ['lib.transition.directive'];
const X = ['lib.transition.crossfade.directive'];
const A = ['lib.animate.flip.directive'];
const linear = { duration: 128, easing: fn('linear') };
const base = { opacity: '0.5', transform: 'none', filter: 'none' };
const turned = { opacity: '0.8', transform: 'rotate(10deg)', filter: 'contrast(2)' };

/** Every function in a bidirectional directive, and in two directives with a delay. */
/** @type {[string, Params, Params, Record<string, string>, Record<string, string>][]} */
const FUNCTIONS = [
	['fade', {}, {}, base, turned],
	['blur', { amount: 8 }, { amount: '2rem', opacity: 0.25 }, base, turned],
	['fly', { x: 40, y: -8 }, { y: '50%', opacity: 0.5 }, base, turned],
	['scale', { start: 0.5 }, { opacity: 0.25 }, base, turned],
	['slide', {}, { axis: 'x' }, { opacity: '1', height: '32px', paddingTop: '4px', marginTop: 'auto' }, { opacity: '1', width: '64px', paddingLeft: '2px', height: 'auto' }],
	['draw', {}, { delay: 64 }, { strokeLinecap: 'butt', strokeWidth: '4px' }, { strokeLinecap: 'round', strokeWidth: '4px' }]
];
for (const [f, p, q, s1, s2] of FUNCTIONS) {
	const tag = f === 'draw' ? 'path' : 'p';
	emit(`directive-${f}`, T, `${f} in transition:, in: and out: directives plays with the configuration that it returns: the styles are those of its css at the current progress, an intro removes them at its end, and an outro removes the element`, {
		blocks: [
			{ kind: 'if', tag, dirs: [{ d: 'transition', f, p: { ...linear, ...p } }], style: s1 },
			{ kind: 'each', tag, dirs: [{ d: 'in', f, p: { ...linear, delay: 32, ...q } }, { d: 'out', f, p: { ...linear, duration: 64, ...p } }], style: s2 }
		],
		mount: [[], [1]],
		// the outro starts at 192, and is reversed at 224
		steps: [[[0], [2, 1]], 32, 96, 128, 192, [[], [2]], 224, [[0], [2]], 256, 288, [[], []], 448]
	});
}
emit('directive-defaults', T, 'without parameters the transitions last 400 ms (draw: 800 ms) and start with the declarations of their css at progress 0', {
	blocks: [...FUNCTIONS.map(([f, , , s]) => /** @type {Block} */ ({ kind: 'if', tag: f === 'draw' ? 'path' : 'p', dirs: [{ d: 'transition', f }], style: s }))],
	mount: [[], [], [], [], [], []],
	steps: [[[0], [0], [0], [0], [0], [0]], 0, 399, 401, 799, 801, [[], [], [], [], [], []], 801, 1200, 1202, 1602]
});
emit('directive-each-group', T, 'items of one update of a keyed each block play the function with the parameters object of their directive, and are removed together', {
	blocks: [{ kind: 'each', dirs: [{ d: 'transition', f: 'fly', p: { ...linear, x: 'k' } }], style: { opacity: '1', transform: 'none' } }, { kind: 'each', dirs: [{ d: 'in', f: 'fade', p: linear }] }],
	mount: [[1, 2, 3], [1, 2]],
	steps: [[[4, 2], [3, 2]], 32, [[4, 3, 2], [3]], 64, 128, 160, 256]
});

const cross = (/** @type {number} */ i, p = {}, q = p) => /** @type {D[]} */ ([{ d: 'in', f: [i, 'receive'], p: { key: 'k', ...p } }, { d: 'out', f: [i, 'send'], p: { key: 'k', ...q } }]);
const list = (/** @type {any} */ p = {}, /** @type {any} */ q = p) => /** @type {Block} */ ({ kind: 'each', dirs: cross(0, p, q), style: base });
emit('crossfade-lists', X, 'an item that leaves one list with send and enters another with receive in one flush: each is animated from the rectangle of the other one; items without a counterpart use the fallback', {
	pairs: [{ ...linear, fallback: fn('fallback') }],
	blocks: [list(), { ...list(), style: { opacity: '0.8', transform: 'rotate(10deg)' } }],
	mount: [[1, 2, 3], [4]],
	steps: [[[3, 2], [4, 1]], 32, 128, [[5], [4, 1, 2]], 160, 224, 256, [[5, 4], [1, 2]], 288, 384]
});
emit('crossfade-if', X, 'crossfade between two if blocks, with the parameters of each directive, and a fallback when only one of them changes', {
	pairs: [{ fallback: fn('fallback'), duration: 64, easing: fn('linear') }],
	blocks: [
		{ kind: 'if', dirs: cross(0, { duration: 128 }, {}), style: base },
		{ kind: 'if', dirs: cross(0, {}, { delay: 32 }), style: turned }
	],
	mount: [[0], []],
	steps: [[[], [0]], 32, 64, [[0], []], 96, 128, 192, [[], []], 224, 288, [[], [0]], 320, 384]
});
emit('crossfade-flushes', X, 'elements with the same key that leave and enter in different flushes, or with different keys or different calls of crossfade in one flush, are not counterparts', {
	pairs: [{ ...linear, fallback: fn('fallback') }, { ...linear, fallback: fn('fallback') }],
	blocks: [list(), list(), { kind: 'each', dirs: cross(1), style: base }],
	mount: [[1, 2, 3], [], []],
	steps: [[[2, 3], [], []], [[2, 3], [1], []], 32, 96, [[3], [], [2]], 128, 192, [[], [4], []], 224, 288]
});
emit('crossfade-both', X, 'in one flush, pairs in both directions, a pair of another crossfade, and an element that uses the fallback; a fallback that ends at once', {
	pairs: [{ ...linear, fallback: fn('at_once') }, { ...linear, duration: 64 }],
	blocks: [list(), list(), { kind: 'if', dirs: cross(1, { key: 9 }), style: base }, { kind: 'if', dirs: cross(1, { key: 9 }), style: turned }],
	mount: [[1, 2, 5], [3], [0], []],
	steps: [[[3], [2, 1], [], [0]], 32, 64, 128, [[], [2, 1], [0], [0]], 160, 256]
});
emit('crossfade-again', X, 'an item that is selected again with receive while its outro plays is a counterpart of the item that leaves with send in the same flush', {
	pairs: [{ ...linear, fallback: fn('fallback') }],
	blocks: [list(), { kind: 'each', dirs: [cross(0)[1]], style: base }],
	mount: [[1], []],
	steps: [[[], [1]], 32, [[1], []], 64, 160]
});

emit('crossfade-two-receivers', X, 'when two elements are inserted with receive and the key of an element that leaves with send, the first one is its counterpart and the second one uses the fallback', {
	pairs: [{ ...linear, fallback: fn('fallback') }],
	blocks: [{ kind: 'each', dirs: [cross(0)[1]], style: base }, { kind: 'each', dirs: [cross(0)[0]], style: base }, { kind: 'each', dirs: [cross(0)[0]], style: base }],
	mount: [[1], [], []],
	steps: [[[], [1], [1]], 32, 96, 160]
});

const row = { opacity: '1', transform: 'none', transformOrigin: '0px 0px' };
const flips = (p = linear, dirs = /** @type {D[]} */ ([]), style = row) => /** @type {Block} */ ({ kind: 'each', dirs, flip: p, style });
emit('flip-reorder', A, 'items that move are translated and scaled from their old rectangle, at every step with the current progress; an item that does not move is not animated; the order is that of the collection at once; the styles are removed at the end', {
	blocks: [flips(), flips({ duration: fn('double'), easing: fn('linear'), delay: 32 }, [], { ...row, transform: 'rotate(10deg)', transformOrigin: '32px 8px' })],
	mount: [[1, 2, 3], [1, 2]],
	steps: [[[3, 2, 1], [1, 2]], 0, 32, 96, 128, [[2, 1, 3], [2, 1]], 160, 192, 256]
});
emit('flip-insert-remove', A, 'items that stay are animated when items are added or removed before them; added items are not, and items that are being removed play their outro; an item that is selected again is not animated', {
	blocks: [flips(linear, [{ d: 'transition', f: 'fade', p: linear }]), flips()],
	mount: [[1, 2, 3], [1, 2, 3]],
	steps: [[[2, 3], [4, 2, 3, 1]], 32, [[1, 3, 2], [2, 3, 1]], 64, 128, 192]
});
emit('flip-abort', A, 'an item that moves again before its animation has finished starts a new animation at progress 0 from its rectangle before the new update, and its animation ends when it is back', {
	blocks: [flips()],
	mount: [[1, 2, 3]],
	steps: [[[2, 3, 1]], 64, [[1, 2, 3]], 64, 96, 128, 160, 192]
});
emit('flip-zoom', A, 'the translation is divided by the zoom of the element', {
	blocks: [flips()],
	zoom: 2,
	mount: [[1, 2]],
	steps: [[[2, 1]], 32, 128]
});
emit('flip-crossfade', [...X, ...A], 'two lists with crossfade and flip: an item moves to the other list as a pair, and the items that stay close the gap', {
	pairs: [{ ...linear, fallback: fn('fallback') }],
	blocks: [flips({ ...linear, duration: 64 }, cross(0)), flips({ ...linear, duration: 64 }, cross(0))],
	mount: [[1, 2, 3], [4]],
	steps: [[[2, 3], [1, 4]], 32, 64, 128, [[3, 2], [4]], 160, 224]
});

// ---- pseudorandom scenarios -----------------------------------------------------------------------
{
	let state = 2106n;
	const random = () => {
		state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
		return Number(state >> 11n) * 2 ** -53;
	};
	const pick = (/** @type {any[]} */ l) => l[Math.floor(random() * l.length)];
	const times = () => ({ duration: pick([64, 128, 128]), easing: fn('linear'), ...(random() < 0.25 ? { delay: 32 } : {}) });
	const own = () => {
		const [f, p, q] = pick(FUNCTIONS.slice(0, 4));
		return { f, p: { ...times(), ...pick([p, q]), key: 'k' } };
	};
	for (let made = 0, tries = 0; made < RANDOM && tries < RANDOM * 20; tries++) {
		/** @type {Scenario} */
		const s = {
			pairs: [0, 1].map(() => ({ ...times(), ...(random() < 0.7 ? { fallback: fn(pick(['fallback', 'at_once'])) } : {}) })),
			blocks: Array.from({ length: 3 }, () => {
				const dirs = pick([() => cross(0), () => cross(0, { duration: 64 }), () => cross(1), () => [{ d: 'transition', ...own() }], () => [{ d: 'in', ...own() }, { d: 'out', ...own() }], () => []])();
				return /** @type {Block} */ (random() < 0.4 ? flips(times(), dirs) : { kind: pick(['if', 'each', 'each']), dirs, style: pick([base, turned]) });
			}),
			mount: [],
			steps: []
		};
		const keys = () => s.blocks.map((b) => (b.kind === 'if' ? pick([[], [0]]) : [0, 1, 2, 3].map((k) => ({ k, r: random() })).sort((x, y) => x.r - y.r).slice(0, pick([0, 1, 2, 3, 4])).map((x) => x.k)));
		s.mount = keys();
		for (let t = 0; s.steps.length < 11; ) {
			if (random() < 0.4 || s.steps.length === 0) s.steps.push(keys());
			else s.steps.push((t += pick([0, 32, 32, 64, 96])));
		}
		if (emit(`random-${String(made).padStart(3, '0')}`, [...T, ...X, ...A], `a pseudorandom scenario with functions of svelte/transition, crossfade and flip (${made})`, s, true)) made++;
	}
}

// ---- output -------------------------------------------------------------------------------------
const existing = new Set(fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : []);
if (check) {
	const problems = [];
	for (const [f, text] of files) {
		if (!existing.has(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of existing) if (!files.has(f)) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${files.size / 2} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${files.size / 2} tests to ${path.relative(ROOT, OUT)}`);
}
