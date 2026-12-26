#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-05) for `crossfade`
 * (sec-transition-crossfade) and `flip` (sec-animate-flip), from the Lean model of
 * SvelteRender/Pkg21StdlibMotion05*.lean: the command `svelte-model crossfade-flip`, which runs
 * `crossfade`, `callT`, `callDeferred`, `flip` and `cssText`, the functions that the theorems are about.
 *
 * A crossfade test is a list of programs: elements with rectangles, parameters objects with prototype
 * chains, and steps that call `send`, `receive` or a deferred configuration. A flip test is a list of calls.
 *
 * Before it writes, the script checks the model itself, and fails if
 * - a term of the model is not the parsed function of node_modules/svelte/src/animate/index.js (`flip`)
 *   or src/transition/index.js (`crossfade`, its inner functions `crossfade` and `transition`); `get_zoom` and `assign`,
 *   which are definitions of the model, are compared with the text here;
 * - on 600 pseudorandom programs and 600 pseudorandom calls of `flip`, the model and the real modules in
 *   Node.js, with stubs of the elements and of `getComputedStyle`, differ in a result, in one character of a
 *   css text, or in the order of the layout reads and the calls of the user's functions;
 * - a css text does not have the declarations of the clause.
 *
 *   node tools/lean-packages/21-stdlib-motion-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'acorn';
import { crossfade } from 'svelte/transition';
import { flip } from 'svelte/animate';
import { transitionTerms } from './lib/transition-ast.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-21-stdlib-motion-05');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const out = JSON.parse(execFileSync(BIN, ['crossfade-flip'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return out;
};

// ---- the terms of the model against the source ------------------------------------------------
const squeeze = (/** @type {string} */ s) => s.replace(/\/\*\*[\s\S]*?\*\//g, '').replace(/^\s*\/\/.*$/gm, '').replace(/\s+/g, ' ').trim();
const source = (/** @type {string} */ f) => fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src', f), 'utf8');
function same(/** @type {string} */ what, /** @type {string} */ a, /** @type {string} */ b) {
	if (a !== b) throw new Error(`${what} in the model is not that of the file:\n${a}\n${b}`);
}

/** The function `flip` as a term, by the normalizations that Pkg21StdlibMotion05Flip.lean lists. */
function flipTerm(/** @type {string} */ code) {
	const program = /** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module' }));
	const [imported, exported, zoom, ...more] = program.body;
	const text = (/** @type {any} */ n) => squeeze(code.slice(n.start, n.end));
	if (more.length) throw new Error('svelte/animate has more statements');
	same('the import', "import { cubicOut } from '../easing/index.js';", text(imported));
	same(
		'get_zoom',
		"function get_zoom(element) { if ('currentCSSZoom' in element) { return (element.currentCSSZoom); } var current = element; var zoom = 1; while (current !== null) { zoom *= +getComputedStyle(current).zoom; current = (current.parentElement); } return zoom; }",
		text(zoom)
	);
	let f = text(exported).replace(/ \/\/ https:\S+/, '');
	const D = 'Math.sqrt(dx * dx + dy * dy)';
	for (const [from, to] of [
		['export function flip(node, { from, to }, params = {}) { var { delay = 0, duration = (d) => Math.sqrt(d) * 120, easing = cubicOut } = params;', 'export function flip(node, { delay = 0, duration = flip_duration, easing = cubic_out } = {}) {'],
		["var [ox, oy] = style.transformOrigin.split(' ').map(parseFloat);", 'var ox = parseFloat($origin[0]); var oy = parseFloat($origin[1]);'],
		['ox /= node.clientWidth;', 'ox = ox / $width;'],
		['oy /= node.clientHeight;', 'oy = oy / $height;'],
		['node.clientWidth /', '$width /'],
		['node.clientHeight /', '$height /'],
		['get_zoom(node)', '$zoom'],
		[`typeof duration === 'function' ? duration(${D}) : duration`, `duration === flip_duration ? Math.sqrt(${D}) * 120 : typeof duration === 'function' ? duration(${D}) : duration`],
		[
			'(t, u) => { var x = u * dx; var y = u * dy; var sx = t + u * dsx; var sy = t + u * dsy; return `transform: ${transform} translate(${x}px, ${y}px) scale(${sx}, ${sy});`; }',
			'(t, u) => `transform: ${transform} translate(${u * dx}px, ${u * dy}px) scale(${t + u * dsx}, ${t + u * dsy});`'
		]
	]) {
		if (f.split(from).length !== 2) throw new Error(`flip has changed: ${from} not found once in\n${f}`);
		f = f.replace(from, () => to);
	}
	const own = 'function cubic_out(t) { return t; }\nfunction flip_duration(t) { return t; }\n';
	const names = /** @type {Record<string, string>} */ ({ $origin: "style.transformOrigin.split(' ')", $width: 'node.clientWidth', $height: 'node.clientHeight', $zoom: 'get_zoom(node)' });
	return transitionTerms(own + f).functions.flip.replace(/"(\$\w+)"/g, (_, n) => JSON.stringify(names[n]));
}

/** The statements of `transition` inside `crossfade`, and the returned Array. */
function crossfadeTerms(/** @type {string} */ code) {
	const program = /** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module' }));
	const text = (/** @type {any} */ n) => squeeze(code.slice(n.start, n.end));
	const f = program.body.map((/** @type {any} */ n) => n.declaration).find((/** @type {any} */ n) => n?.id?.name === 'crossfade');
	same('the parameter of crossfade', '{ fallback, ...defaults }', f.params.map(text).join());
	const [a, b, , transition, ret] = f.body.body;
	same('to_receive', 'const to_receive = new Map();', text(a));
	same('to_send', 'const to_send = new Map();', text(b));
	const pm = (/** @type {any} */ n) => (n.name === 'items' || n.name === 'counterparts' ? `.${n.name}` : '?');
	/** @returns {string} */
	const block = (/** @type {any[]} */ list) => {
		if (!list.length) return '.done';
		const [s, ...r] = list;
		const fail = () => {
			throw new Error(`unsupported statement ${text(s)}`);
		};
		const call = (/** @type {any} */ n) => {
			if (n?.type !== 'CallExpression' || n.callee.type !== 'MemberExpression' || text(n.arguments[0]) !== 'params.key') return fail();
			return { m: pm(n.callee.object), op: n.callee.property.name, rest: n.arguments.slice(1).map(text).join() };
		};
		if (s.type === 'ExpressionStatement') {
			const { m, op, rest } = call(s.expression);
			if (op === 'set' && rest === 'node') return `(.set ${m} ${block(r)})`;
			if (op === 'delete' && !rest) return `(.del ${m} ${block(r)})`;
		}
		if (s.type === 'VariableDeclaration') {
			const { m, op, rest } = call(s.declarations[0].init);
			if (op === 'get' && !rest && s.declarations.length === 1) return `(.get ${JSON.stringify(s.declarations[0].id.name)} ${m} ${block(r)})`;
		}
		if (s.type === 'IfStatement' && !s.alternate) {
			const { m, op, rest } = call(s.test);
			if (op === 'has' && !rest) return `(.ifHas ${m} ${block(s.consequent.body)} ${block(r)})`;
		}
		if (s.type === 'ReturnStatement') {
			const n = s.argument;
			if (n.type === 'ArrowFunctionExpression' && !n.params.length) return `(.thunk ${block(n.body.body)})`;
			if (n.type === 'CallExpression' && n.callee.name === 'crossfade' && n.arguments.length === 3 && n.arguments.slice(1).map(text).join() === 'node,params')
				return `(.config ${JSON.stringify(n.arguments[0].name)})`;
			if (text(n) === 'fallback && fallback(node, params, intro)') return '.fallback';
		}
		return fail();
	};
	same('the parameters of transition', 'items,counterparts,intro', transition.params.map(text).join());
	const inner = transition.body.body[0].argument;
	same('the parameters of send and receive', 'node,params', inner.params.map(text).join());
	return {
		make: block(inner.body.body),
		pair: ret.argument.elements.map((/** @type {any} */ e) => {
			same('the call of transition', 'transition', e.callee.name);
			return e.arguments.map(text);
		})
	};
}
{
	const terms = model({ terms: true });
	const line = (/** @type {string} */ s) => s.replace(/\n */g, ' ');
	same('flip', line(terms.flip), line(flipTerm(source('animate/index.js'))));
	same('the configuration of crossfade', line(terms.config).replace(/\\u0009/g, '\\t'), line(transitionTerms(source('transition/index.js')).functions.crossfade).replace(/\\u0009/g, '\\t'));
	const c = crossfadeTerms(source('transition/index.js'));
	same('transition', terms.make, c.make);
	same('the Array of crossfade', JSON.stringify(terms.pair), JSON.stringify(c.pair));
}

// ---- values ---------------------------------------------------------------------------------------
/** A Number in the notation of the model. */
function encode(/** @type {number} */ x) {
	if (!Number.isFinite(x)) return String(x);
	if (x === 0) return Object.is(x, -0) ? '-0' : '0';
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	while (Math.abs(x) >= 2 ** 53) (x /= 2), e++;
	return [x, e];
}
const number = (/** @type {any} */ v) => (typeof v === 'string' ? Number(v) : Number(v[0]) * 2 ** v[1]);

/** A function of the user, by its number: x => x, x => 1 - x, x => x * 2, () => 7. */
class Fn {
	constructor(/** @type {number} */ i) {
		this.i = i;
	}
}
const fn = [0, 1, 2, 3].map((i) => new Fn(i));
const IMPL = [(/** @type {any} */ x) => x, (/** @type {any} */ x) => 1 - x, (/** @type {any} */ x) => x * 2, () => 7];
const FNS = '[(x) => x, (x) => 1 - x, (x) => x * 2, () => 7]';

function encodeValue(/** @type {any} */ v) {
	if (v === undefined) return 'undefined';
	if (v === null) return 'null';
	if (typeof v === 'boolean') return v;
	if (typeof v === 'number') return { num: encode(v) };
	if (typeof v === 'string') return { str: v };
	return { fn: v.i };
}
const SAMPLES = [0, 0.125, 0.4, 0.75, 1];

/**
 * @typedef {Array<[string, any, boolean]>} Level own properties: name, value, enumerable
 * @typedef {{ call: 'send' | 'receive', node: number, params: number } | { run: number }} Step
 * @typedef {{ arg: Level[], objects: Level[][], nodes: Array<{ style: Record<string, string>, rect: Record<string, number> }>, steps: Step[], calls: Array<[number, number]> }} Program
 * @typedef {{ style: Record<string, string>, zooms: string[], current?: any, client: [number, number], from: Record<string, number>, to: Record<string, number>, params?: Record<string, any> | null, omitted?: boolean, calls: Array<[number, number]> }} Flip
 */
const numbers = (/** @type {Record<string, number>} */ o) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, encode(v)]));
const levels = (/** @type {Level[]} */ o) => o.map((l) => l.map(([k, v, e]) => [k, encodeValue(v), e]));
const inputOf = {
	program: (/** @type {Program} */ p) => ({
		crossfade: { arg: levels(p.arg), objects: p.objects.map(levels), nodes: p.nodes.map((n) => ({ style: n.style, rect: numbers(n.rect) })), steps: p.steps, calls: p.calls.map((c) => c.map(encode)), samples: SAMPLES.map(encode) }
	}),
	flip: (/** @type {Flip} */ f) => ({
		flip: {
			style: f.style, zooms: f.zooms, ...('current' in f ? { current: encodeValue(f.current) } : {}), client: f.client.map(encode), from: numbers(f.from), to: numbers(f.to),
			params: f.params ? { props: Object.entries(f.params).map(([k, v]) => [k, encodeValue(v)]) } : encodeValue(f.params), calls: f.calls.map((c) => c.map(encode)), samples: SAMPLES.map(encode)
		}
	})
};

/** The declarations of a css text, normalized as sec-stdlib-motion-conventions allows. */
function decls(/** @type {string} */ css) {
	return css.split(';').map((s) => s.trim()).filter(Boolean).map((s) => {
		const i = s.indexOf(':');
		return [s.slice(0, i).trim(), s.slice(i + 1).trim().replace(/\s+/g, ' ').replace(/ ?, ?/g, ', ')];
	});
}
const declared = (/** @type {[string, string][]} */ l) => decls(l.map((d) => d.join(':')).join(';'));

// ---- the model against the modules in Node.js ----------------------------------------------------
/** Runs a program or a call with the real modules: the results and the events. */
class Real {
	/** @type {any[]} */ log = [];
	fns = IMPL.map((f, i) => (/** @type {any[]} */ ...args) => (this.log.push({ call: { fn: i }, args: args.map((a) => this.name(a)) }), /** @type {any} */ (f)(...args)));
	/** @type {any[]} */ nodes = [];
	/** @type {any[]} */ objects = [];
	changed = false;
	constructor() {
		/** @type {any} */ (globalThis).getComputedStyle = (/** @type {any} */ n) => {
			this.log.push({ style: n.i });
			return new Proxy({}, { get: (_, p) => (this.changed ? 'later' : (n.style[p] ?? '')) });
		};
	}
	value = (/** @type {any} */ v) => (v instanceof Fn ? this.fns[v.i] : v);
	name(/** @type {any} */ v) {
		if (this.nodes.includes(v)) return { node: this.nodes.indexOf(v) };
		if (this.objects.includes(v)) return { object: this.objects.indexOf(v) };
		if (this.fns.includes(v)) return { fn: this.fns.indexOf(v) };
		return typeof v === 'function' ? 'own' : encodeValue(v);
	}
	object = (/** @type {Level[]} */ o) => o.reduceRight((proto, l) => Object.create(proto, Object.fromEntries(l.map(([k, v, e]) => [k, { value: this.value(v), enumerable: e }]))), Object.prototype);
	config(/** @type {any} */ c, /** @type {Array<[number, number]>} */ calls) {
		this.changed = true;
		const css = calls.map(([t, u]) => c.css(t, u));
		this.changed = false;
		return { keys: Object.keys(c), delay: this.name(c.delay), duration: this.name(c.duration), easing: this.name(c.easing), samples: typeof c.easing === 'function' ? SAMPLES.map((t) => this.name(c.easing(t))) : null, css };
	}
	/** The result of a step, and its events. */
	step(/** @type {() => any} */ f, /** @type {Array<[number, number]>} */ calls) {
		this.log = [];
		let r;
		try {
			r = f();
		} catch {
			return { events: this.log, result: 'throws' };
		}
		const events = this.log;
		this.log = [];
		const isConfig = r !== null && typeof r === 'object' && 'css' in r;
		return { events, raw: r, result: isConfig ? { config: this.config(r, calls) } : { value: this.name(r) } };
	}
	program(/** @type {Program} */ p) {
		this.nodes = p.nodes.map((n, i) => ({ i, style: n.style, getBoundingClientRect: () => (this.log.push({ rect: i }), this.changed ? { left: NaN, top: NaN, width: NaN, height: NaN } : n.rect) }));
		this.objects = p.objects.map(this.object);
		const pair = /** @type {any} */ (crossfade(/** @type {any} */ (this.object(p.arg))));
		if (!Array.isArray(pair) || pair.length !== 2) throw new Error('crossfade does not return a pair');
		/** @type {any[]} */
		const raws = [];
		return p.steps.map((s) => {
			const out = this.step(() => ('run' in s ? raws[s.run]() : pair[s.call === 'send' ? 0 : 1](this.nodes[s.node], this.objects[s.params])), p.calls);
			raws.push(out.raw);
			return 'call' in s && typeof out.raw === 'function' ? { ...out, result: 'deferred' } : out;
		});
	}
	flip(/** @type {Flip} */ f) {
		/** @type {any} */
		let parent = null;
		for (let i = f.zooms.length - 1; i >= 0; i--) parent = { i, style: { ...(i ? {} : f.style), zoom: f.zooms[i] }, parentElement: parent };
		Object.assign(parent, { clientWidth: f.client[0], clientHeight: f.client[1] }, 'current' in f ? { currentCSSZoom: f.current } : {});
		const params = f.params && Object.fromEntries(Object.entries(f.params).map(([k, v]) => [k, this.value(v)]));
		return this.step(() => flip(parent, /** @type {any} */ ({ from: f.from, to: f.to }), /** @type {any} */ (params)), f.calls);
	}
}

/** Whether two values of the output are the same; Numbers up to the error of `Math.sqrt` of the model. */
function sameValue(/** @type {any} */ m, /** @type {any} */ r) {
	if (r === 'own') return typeof m === 'object' && 'own' in m;
	if (m?.num !== undefined && r?.num !== undefined) {
		const [a, b] = [number(m.num), number(r.num)];
		return Object.is(a, b) || Math.abs(a - b) <= 1e-12 * Math.max(1, Math.abs(b));
	}
	return JSON.stringify(m) === JSON.stringify(r);
}
/** Compares the output of the model for one step or call with the real one. */
function compare(/** @type {any} */ m, /** @type {any} */ r, /** @type {any} */ input) {
	const fail = (/** @type {string} */ what, /** @type {any} */ a, /** @type {any} */ b) => {
		throw new Error(`${what} differs for ${JSON.stringify(input)}:\nmodel     ${JSON.stringify(a)}\nreference ${JSON.stringify(b)}`);
	};
	const flat = (/** @type {any[]} */ l) => l.flatMap((e) => ('call' in e ? [{ call: e.call }, ...e.args] : [e]));
	// a call of the module's own default duration cannot be observed
	const [a, b] = [flat(m.events.filter((/** @type {any} */ e) => !('own' in Object(e.call)))), flat(r.events)];
	if (a.length !== b.length || a.some((x, i) => !sameValue(x, b[i]))) fail('the events', m.events, r.events);
	if (m.result.config && r.result.config) {
		const [c, d] = [m.result.config, r.result.config];
		if (c.keys.join() !== d.keys.join()) fail('the list of keys', c.keys, d.keys);
		for (const k of ['delay', 'duration', 'easing']) if (!sameValue(c[k], d[k])) fail(k, c[k], d[k]);
		if (d.samples && !d.samples.every((/** @type {any} */ v, /** @type {number} */ i) => sameValue(c.samples[i], v))) fail('easing', c.samples, d.samples);
		if (JSON.stringify(c.css) !== JSON.stringify(d.css)) fail('css', c.css, d.css);
		c.css.forEach((/** @type {string} */ s, /** @type {number} */ i) => {
			const [x, y] = [JSON.stringify(decls(s)), JSON.stringify(declared(c.decls[i]))];
			if (x !== y) fail('the declaration list', y, x);
		});
	} else if (m.result.value !== undefined && r.result.value !== undefined) {
		if (!sameValue(m.result.value, r.result.value)) fail('the value', m.result.value, r.result.value);
	} else if (JSON.stringify(m.result) !== JSON.stringify(r.result)) fail('the result', m.result, r.result);
}
/** The outputs of the model for programs, compared with the module. */
function programs(/** @type {Program[]} */ list) {
	const outs = model({ batch: list.map(inputOf.program) });
	list.forEach((p, i) => new Real().program(p).forEach((r, j) => compare(outs[i][j], r, { step: j, ...inputOf.program(p) })));
	return outs;
}
/** The outputs of the model for calls of flip, compared with the module. */
function flips(/** @type {Flip[]} */ list) {
	const outs = model({ batch: list.map(inputOf.flip) });
	list.forEach((f, i) => {
		const m = outs[i];
		const r = new Real().flip(f);
		if (m.throws) return compare({ events: [], result: 'throws' }, r, f);
		// the model does not list the reads of get_zoom, which come after that of the element
		const zooms = 'current' in f ? [] : f.zooms.map((_, style) => ({ style }));
		compare({ events: [m.events[0], ...zooms, ...m.events.slice(1)], result: { config: m.config } }, r, inputOf.flip(f));
	});
	return outs;
}

{
	let state = 2105n;
	const random = () => {
		state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
		return Number(state >> 11n) * 2 ** -53;
	};
	const pick = (/** @type {any[]} */ l) => l[Math.floor(random() * l.length)];
	const pools = /** @type {Record<string, () => any>} */ ({
		delay: () => pick([undefined, null, 0, 100, random() * 1000]),
		duration: () => pick([undefined, null, 0, 250, 'x', fn[0], fn[2], fn[3]]),
		easing: () => pick([undefined, null, ...fn]),
		fallback: () => pick([undefined, null, false, 0, '', NaN, 5, 'x', fn[0], fn[3], fn[3]]),
		key: () => pick([1, 1, 1, '1', 0, -0, NaN, undefined, null, true, fn[0]])
	});
	const object = (/** @type {string[]} */ names, /** @type {number} */ share) =>
		Array.from({ length: pick([1, 1, 2, 3]) }, () => names.filter(() => random() < share).map((k) => /** @type {[string, any, boolean]} */ ([k, pools[k](), random() < 0.75])));
	const rect = () => ({ left: Math.round(random() * 500), top: random() * 100, width: pick([0, 40, 100 * random()]), height: pick([10, 25]) });
	const transform = () => pick(['none', '', 'matrix(1, 0, 0, 1, 10, 20)', 'scale(2)']);
	const calls = () => /** @type {Array<[number, number]>} */ ([[0, 1], [random(), random()], [pick([-0, NaN, 1e-9, 3]), pick([-0, Infinity, -2, 1e21])]]);
	/** @type {Program[]} */
	const list = [];
	for (let i = 0; i < 600; i++) {
		/** @type {Step[]} */
		const steps = [];
		const recorded = [];
		for (let j = 0; j < 9; j++) {
			if (recorded.length && random() < 0.55) steps.push({ run: pick(recorded) });
			else recorded.push(steps.push({ call: pick(['send', 'receive']), node: pick([0, 1, 2]), params: pick([0, 1, 2]) }) - 1);
		}
		list.push({
			arg: object(['delay', 'duration', 'easing', 'fallback'], 0.5),
			objects: [0, 1, 2].map(() => {
				const o = object(['delay', 'duration', 'easing', 'fallback'], 0.4);
				o[pick([0, o.length - 1])].push(['key', pools.key(), random() < 0.9]);
				return o;
			}),
			nodes: [0, 1, 2].map(() => ({ style: { opacity: pick(['0', '1', '0.5', '', '1e-7']), transform: transform() }, rect: rect() })),
			steps,
			calls: calls()
		});
	}
	programs(list);
	const zoom = () => pick(['1', '1', '2', '0.5', '1.1', '']);
	flips(
		Array.from({ length: 600 }, (_, i) => ({
			style: { transform: transform(), transformOrigin: pick(['0px 0px', '50px 25px', '12.5px 7.25px', '10px', '3px 4px 5px', '', 'left top']) },
			zooms: Array.from({ length: pick([1, 2, 3, 4]) }, zoom),
			...(random() < 0.5 ? { current: pick([1, 2, 0.5, 1.1, 0]) } : {}),
			client: /** @type {[number, number]} */ ([pick([100, 50, 0, 33]), pick([20, 100])]),
			from: rect(),
			to: rect(),
			params: i === 0 ? null : i === 1 ? undefined : Object.fromEntries(['delay', 'duration', 'easing'].filter(() => random() < 0.6).map((k) => [k, pools[k]()])),
			calls: calls()
		}))
	);
}

// ---- tests ----------------------------------------------------------------------------------------
/** A value as JavaScript source of a test. */
function js(/** @type {any} */ v) {
	if (v instanceof Fn) return `fns[${v.i}]`;
	if (Object.is(v, -0)) return '-0';
	return typeof v === 'string' ? JSON.stringify(v) : String(v);
}
/** A value of the output of the model as source. */
function outJs(/** @type {any} */ v) {
	if (typeof v !== 'object') return String(v);
	if ('num' in v) return js(number(v.num));
	if ('str' in v) return JSON.stringify(v.str);
	return 'fn' in v ? `fns[${v.fn}]` : 'node' in v ? `node(${v.node})` : `object(${v.object})`;
}
const kebab = (/** @type {string} */ s) => s.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase());
const cssOf = (/** @type {Record<string, string>} */ style) => JSON.stringify(Object.entries(style).map(([k, v]) => `${kebab(k)}: ${v}`).join('; '));
const fields = (/** @type {Record<string, any>} */ o) => `{ ${Object.entries(o).map(([k, v]) => `${k}: ${js(v)}`).join(', ')} }`.replace('{  }', '{}');
const levelsJs = (/** @type {Level[]} */ o) => `[${o.map((l) => `[${l.map(([k, v, e]) => `[${JSON.stringify(k)}, ${js(v)}, ${e}]`).join(', ')}]`).join(', ')}]`;

function configJs(/** @type {any} */ c, /** @type {Array<[number, number]>} */ calls) {
	const easing = 'own' in Object(c.easing) ? `[${c.samples.map(outJs).join(', ')}]` : outJs(c.easing);
	const css = calls.map(([t, u], i) => `[${js(t)}, ${js(u)}, ${JSON.stringify(declared(c.decls[i]))}]`);
	return `delay: ${outJs(c.delay)}, duration: ${outJs(c.duration)}, easing: ${easing}, css: [${css.join(', ')}]`;
}
const eventsJs = (/** @type {any[]} */ l) => `[${l.filter((e) => 'call' in e && 'fn' in Object(e.call)).map((e) => `[${outJs(e.call)}, [${e.args.map(outJs).join(', ')}]]`).join(', ')}]`;

const HEAD = `// Generated by tools/lean-packages/21-stdlib-motion-05.js from the Lean model of crossfade and flip
// (formal/lean/SvelteRender/Pkg21StdlibMotion05*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

const SAMPLES = ${JSON.stringify(SAMPLES)};
/** The calls of the functions given as parameters: [function, arguments]. */
let log = [];
const fns = ${FNS}.map((f) => {
	const logged = (...args) => (log.push([logged, args]), f(...args));
	return logged;
});

/** The numbers of a text (odd positions) and the text between them. */
const split = (s) => s.split(/(-?(?:\\d+\\.?\\d*|\\.\\d+)(?:e[-+]?\\d+)?)/i);
/** The tolerance of sec-stdlib-motion-conventions. */
const close = (a, b) => Object.is(a, b) || (typeof a === 'number' && typeof b === 'number' && Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(b)));

/** Compares a css text with declarations: properties, order, text and units exactly, numbers with the tolerance. */
function sameDecls(assert, css, expected, message) {
	const actual = css.split(';').map((s) => s.trim()).filter(Boolean).map((s) => {
		const i = s.indexOf(':');
		return [s.slice(0, i).trim(), s.slice(i + 1).trim().replace(/\\s+/g, ' ').replace(/ ?, ?/g, ', ')];
	});
	const same = actual.length === expected.length && actual.every(([p, v], i) => {
		const a = split(v);
		const b = split(expected[i][1]);
		return p === expected[i][0] && a.length === b.length && a.every((s, j) => (j % 2 ? close(Number(s), Number(b[j])) : s === b[j]));
	});
	if (!same) assert.deepEqual(actual, expected, message);
}

/** Compares a configuration. \`easing\` is the given value, or a list of values at SAMPLES. */
function sameConfig(assert, config, expected, message) {
	// the clauses of crossfade and flip do not fix the order of the properties
	assert.deepEqual(Object.keys(config).sort(), ['css', 'delay', 'duration', 'easing'], message);
	assert.ok(!('tick' in config), message + ': tick');
	for (const k of ['delay', 'duration']) assert.ok(close(config[k], expected[k]) || config[k] === expected[k], message + ': ' + k + ' is ' + String(config[k]) + ', not ' + String(expected[k]));
	if (!Array.isArray(expected.easing)) assert.ok(config.easing === expected.easing, message + ': easing is not the parameter');
	else SAMPLES.forEach((t, i) => assert.ok(close(config.easing(t), expected.easing[i]), message + ': easing(' + t + ') is ' + config.easing(t) + ', not ' + expected.easing[i]));
	for (const [t, u, list] of expected.css) sameDecls(assert, config.css(t, u), list, message + ', css(' + t + ', ' + u + ')');
}

/** Compares the calls of the functions of the user since the log was emptied. */
function sameCalls(assert, expected, message) {
	const count = log.length;
	assert.equal(count, expected.length, message + ': number of calls of the given functions');
	expected.forEach(([f, args], i) => {
		assert.ok(log[i][0] === f, message + ': another function was called');
		assert.equal(log[i][1].length, args.length, message + ': number of arguments');
		args.forEach((a, j) => assert.ok(close(log[i][1][j], a) || log[i][1][j] === a, message + ': argument ' + j + ' is ' + String(log[i][1][j])));
	});
}
`;

const PROGRAM = `${HEAD}
/** The elements and the parameters objects of a program: \`node(0)\` in an expected value is the first element. */
const nodes = [];
const objects = [];
const node = (i) => ({ in: nodes, i });
const object = (i) => ({ in: objects, i });
const actual = (v) => (v !== null && typeof v === 'object' && 'in' in v ? v.in[v.i] : v);

/** An object with a prototype chain: a list of levels, each a list of [name, value, enumerable]. */
const create = (levels) => levels.reduceRight((proto, l) => Object.create(proto, Object.fromEntries(l.map(([k, value, enumerable]) => [k, { value, enumerable }]))), Object.prototype);

/** Runs the steps of a program and compares each result, and the calls of the given functions. */
function runProgram(assert, module, program, name) {
	const reads = { count: 0 };
	nodes.length = objects.length = 0;
	// the styles and rectangles of the program are those during a call of a deferred configuration;
	// before, and when css is called, the elements have other ones
	let now = false;
	const page = (on) => {
		now = on;
		nodes.forEach((el, i) => el.setAttribute('style', on ? program.nodes[i].style : 'opacity: 0.3; transform: rotate(77deg)'));
	};
	for (const { rect } of program.nodes) {
		const el = document.createElement('div');
		el.getBoundingClientRect = () => (reads.count++, now ? rect : { left: 901, top: 902, width: 903, height: 904 });
		el.getClientRects = () => (reads.count++, []);
		for (const k of ['offsetWidth', 'offsetHeight', 'offsetLeft', 'offsetTop', 'clientWidth', 'clientHeight']) Object.defineProperty(el, k, { get: () => (reads.count++, 0) });
		document.body.append(el);
		nodes.push(el);
	}
	page(false);
	objects.push(...program.objects.map(create));
	const pair = module.crossfade(create(program.arg));
	assert.ok(Array.isArray(pair) && pair.length === 2, name + ': an Array of two functions');
	const results = [];
	program.steps.forEach((step, i) => {
		const message = name + ', step ' + i;
		log = [];
		if ('call' in step) {
			const before = reads.count;
			const f = pair[step.call === 'send' ? 0 : 1](nodes[step.node], objects[step.params]);
			results.push(f);
			assert.equal(typeof f, 'function', message + ': a deferred configuration');
			assert.equal(reads.count, before, message + ': the layout was read');
			sameCalls(assert, [], message);
			return;
		}
		page(true);
		const result = results[step.run]();
		page(false);
		results.push(result);
		sameCalls(assert, step.calls.map(([f, args]) => [f, args.map(actual)]), message);
		if ('config' in step) sameConfig(assert, result, step.config, message);
		else assert.ok(Object.is(result, actual(step.value)), message + ': returned ' + String(result) + ', not ' + String(actual(step.value)));
	});
}
`;

const FLIP = `${HEAD}
/** Calls \`flip\` for an element in elements with the given zooms, the innermost first. */
function call(module, row) {
	let el;
	let parent = document.body;
	for (const zoom of [...row.zooms].reverse()) {
		el = document.createElement('div');
		el.setAttribute('style', 'zoom: ' + zoom);
		parent.append(el);
		parent = el;
	}
	el.setAttribute('style', row.style + '; zoom: ' + row.zooms[0]);
	Object.defineProperty(el, 'clientWidth', { value: row.client[0] });
	Object.defineProperty(el, 'clientHeight', { value: row.client[1] });
	if ('current' in row) Object.defineProperty(el, 'currentCSSZoom', { value: row.current });
	log = [];
	const rects = { from: row.from, to: row.to };
	const config = row.omitted ? module.flip(el, rects) : module.flip(el, rects, row.params);
	// the base transform is that of the call
	el.style.transform = 'rotate(1deg)';
	return config;
}
`;

/** @type {Map<string, string>} */
const files = new Map();
function emit(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {string} */ module, /** @type {string} */ code, /** @type {string} */ body) {
	files.set(`${name}/main.svelte.js`, `export * from '${module}';\n`);
	files.set(
		`${name}/test.js`,
		`${code}
export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + ' (client only: the functions read computed styles of DOM elements)')},
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
${body}
	}
});
`
	);
}

function emitPrograms(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {Record<string, Program>} */ list) {
	const outs = programs(Object.values(list));
	const rows = Object.entries(list).map(([title, p], i) => {
		const steps = p.steps.map((s, j) => {
			if ('call' in s) return `\t\t\t{ call: '${s.call}', node: ${s.node}, params: ${s.params} }`;
			const { events, result } = outs[i][j];
			if (result === 'throws') throw new Error(`${title}: step ${j} throws`);
			return `\t\t\t{ run: ${s.run}, calls: ${eventsJs(events)}, ${result.config ? `config: { ${configJs(result.config, p.calls)} }` : `value: ${outJs(result.value)}`} }`;
		});
		return `\t${JSON.stringify(title)}: {
		arg: ${levelsJs(p.arg)},
		objects: [${p.objects.map(levelsJs).join(', ')}],
		nodes: [${p.nodes.map((n) => `{ style: ${cssOf(n.style)}, rect: ${fields(n.rect)} }`).join(', ')}],
		steps: [
${steps.join(',\n')}
		]
	}`;
	});
	emit(name, spec, description, 'svelte/transition', `${PROGRAM}\n/** The programs; in an object, the first level has the own properties, the next one those of its prototype. */\nconst programs = {\n${rows.join(',\n')}\n};\n`, '\t\tfor (const [name, program] of Object.entries(programs)) runProgram(assert, module, program, name);');
}

function emitFlips(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {Flip[]} */ list) {
	// the document has two more ancestors, body and html, with a zoom of 1
	const outs = flips(list.map((f) => ({ ...f, zooms: [...f.zooms, '1', '1'] })));
	const rows = list.map((f, i) => {
		const cells = [`style: ${cssOf(f.style)}`, `zooms: ${JSON.stringify(f.zooms)}`];
		if ('current' in f) cells.push(`current: ${js(f.current)}`);
		cells.push(`client: [${f.client.join(', ')}]`, `from: ${fields(f.from)}`, `to: ${fields(f.to)}`, f.omitted ? 'omitted: true' : `params: ${f.params ? fields(f.params) : String(f.params)}`);
		return `\t{ ${cells.join(', ')},\n\t\tcalls: ${eventsJs(outs[i].events)}, ${configJs(outs[i].config, f.calls)} }`;
	});
	emit(
		name,
		spec,
		description,
		'svelte/animate',
		`${FLIP}\n/** The calls, with the expected configuration and calls of the given functions. */\nconst rows = [\n${rows.join(',\n')}\n];\n`,
		`		rows.forEach((row, i) => {
			const message = 'row ' + i;
			const config = call(module, row);
			sameCalls(assert, row.calls, message);
			sameConfig(assert, config, row, message);
		});`
	);
}

/** Own enumerable properties. */
const own = (/** @type {Record<string, any>} */ o) => /** @type {Level} */ (Object.entries(o).map(([k, v]) => [k, v, true]));
const box = (/** @type {number} */ left, /** @type {number} */ top, /** @type {number} */ width, /** @type {number} */ height, style = {}) => ({ style: { opacity: '0.8', transform: 'none', ...style }, rect: { left, top, width, height } });
// at distances of 50 (0 and 1), so that Math.sqrt(d) * 30 is not a round number
const A = box(0, 0, 100, 50, { opacity: '0.5' });
const B = box(30, 40, 50, 200, { transform: 'rotate(2deg)' });
const D = box(300, 10, 10, 10);
/** @type {Array<[number, number]>} */
const ONE = [[0.25, 0.75]];
// u is not 1 - t in the last call, so an implementation that uses one for the other is found
/** @type {Array<[number, number]>} */
const TU = [[0, 1], [0.25, 0.75], [1, 0], [0.7, 0.9]];
const send = (/** @type {number} */ node, params = node) => /** @type {Step} */ ({ call: 'send', node, params });
const receive = (/** @type {number} */ node, params = node) => /** @type {Step} */ ({ call: 'receive', node, params });
const run = (/** @type {number} */ i) => /** @type {Step} */ ({ run: i });
const F = [own({ fallback: fn[3] })];

emitPrograms('crossfade-pair', ['lib.transition.crossfade.pair'], 'send and receive record a node under any key, return a function, and read no layout and call nothing; keys are compared with SameValueZero, and a later node replaces an earlier one under its key', {
	'keys of several types': { arg: F, objects: [1, '1', NaN, null, undefined, true].map((key) => [own({ key })]), nodes: [A, B, D], calls: ONE, steps: [...[0, 1, 2, 3, 4, 5].map((k) => send(0, k)), ...[0, 1, 2, 3, 4, 5].map((k) => receive(1, k)), run(8), run(7), run(1), run(0)] },
	'0 and -0': { arg: F, objects: [[own({ key: 0 })], [own({ key: -0 })]], nodes: [A, B], calls: ONE, steps: [send(0), receive(1), run(0), run(1)] },
	'no key property': { arg: F, objects: [[own({})], [own({ key: undefined })]], nodes: [A, B], calls: ONE, steps: [send(0), receive(1), run(0)] },
	'the last node of a key': { arg: F, objects: [[own({ key: 'k' })]], nodes: [A, B, D], calls: ONE, steps: [send(2, 0), send(0, 0), receive(1, 0), run(2)] }
});

const KEYS = [[own({ key: 'k' })], [own({ key: 'k' })], [own({ key: 'other' })]];
emitPrograms('crossfade-counterpart', ['lib.transition.crossfade.counterpart'], 'a deferred configuration animates its node from the node recorded under the same key by the other function, and removes that entry only', {
	'send first': { arg: F, objects: KEYS, nodes: [A, B], calls: ONE, steps: [send(0), receive(1), run(0), run(1), run(0), run(1)] },
	'receive first': { arg: F, objects: KEYS, nodes: [A, B], calls: ONE, steps: [send(0), receive(1), run(1), run(0), run(1), run(0)] },
	'receive called first': { arg: F, objects: KEYS, nodes: [A, B], calls: ONE, steps: [receive(1), send(0), run(1), run(0)] },
	'the own entry stays': { arg: F, objects: KEYS, nodes: [A, B, D], calls: ONE, steps: [send(0), receive(1), run(0), receive(2, 0), run(3), run(1)] },
	'other keys stay': { arg: F, objects: KEYS, nodes: [A, B, D, B], calls: ONE, steps: [send(0), send(2), receive(1), receive(3, 2), run(0), run(1), run(2), run(3)] },
	'two nodes of one function are no pair': { arg: F, objects: KEYS, nodes: [A, B], calls: ONE, steps: [send(0), send(1), run(0), run(1)] }
});

const pairOf = (/** @type {Record<string, any>} */ d, /** @type {Record<string, any>} */ p, nodes = [A, B], calls = ONE) => ({ arg: [own(d)], objects: [[own({ key: 1, ...p })], [own({ key: 1 })]], nodes, calls, steps: [send(0), receive(1), run(0), run(1)] });
emitPrograms('crossfade-css', ['lib.transition.crossfade.css'], 'the configuration of a counterpart: delay 0, Math.sqrt(d) * 30, cubicOut, and the declarations of opacity, transform-origin and transform with the base transform of the node', {
	'both directions, for several t and u': pairOf({}, {}, [A, B], TU),
	'an axis without movement, a negative one, fractions': pairOf({}, {}, [box(12.5, 7, 30, 40, { opacity: '1' }), box(12.5, 9.25, 90, 10, { opacity: '0' })], TU),
	'the same rectangle': pairOf({}, {}, [A, A], TU),
	'undefined and null': pairOf({}, { delay: undefined, duration: undefined, easing: undefined }),
	'null is used as given': pairOf({}, { delay: null, duration: null, easing: null })
});

emitPrograms('crossfade-params', ['lib.transition.crossfade.params'], 'the parameters of send and receive, own and inherited, win over the own enumerable properties of the argument of crossfade; a duration function is called once with the distance', {
	'parameters of crossfade': pairOf({ delay: 5, duration: 300, easing: fn[1] }, {}),
	'parameters of the call win': pairOf({ delay: 5, duration: 300, easing: fn[1] }, { delay: 6, duration: fn[2], easing: fn[0] }),
	'a parameter undefined of the call hides that of crossfade': pairOf({ delay: 5, duration: fn[2], easing: fn[1] }, { delay: undefined, duration: undefined, easing: undefined }),
	'a duration function of crossfade': pairOf({ duration: fn[0] }, {}),
	'inherited': {
		arg: [own({ duration: 20 }), own({ delay: 7, easing: fn[1], fallback: fn[3] })],
		objects: [[own({ key: 1 }), own({ delay: 3 }), own({ easing: fn[0], delay: 4 })], [own({}), own({ key: 1 })], [own({ key: 2 })]],
		nodes: [A, B, D], calls: ONE, steps: [send(0), receive(1), run(0), run(1), receive(2), run(4)]
	},
	'not enumerable': {
		arg: [[['delay', 7, false], ['duration', 20, true], ['fallback', fn[3], false]]],
		objects: [[[['key', 1, false], ['duration', 9, false]], own({ duration: 8, easing: fn[1] })], [own({ key: 1 })], [own({ key: 2 })]],
		nodes: [A, B, D], calls: ONE, steps: [send(0), receive(1), run(0), run(1), receive(2), run(4)]
	}
});

emitPrograms('crossfade-fallback', ['lib.transition.crossfade.fallback'], 'without a counterpart, fallback is called once with the node, the unmerged parameters object and the intro flag, its result is returned, and the own entry is removed', {
	'send and receive': { arg: [own({ delay: 5, fallback: fn[0] })], objects: [[own({ key: 'x' })], [own({ key: 'y', duration: 3 })]], nodes: [A, B], calls: ONE, steps: [send(0), receive(1), run(0), run(1)] },
	'the entry is removed': { arg: F, objects: [[own({ key: 'x' })]], nodes: [A, B], calls: ONE, steps: [send(0, 0), run(0), receive(1, 0), run(2), send(0, 0), run(4)] },
	'other entries stay': { arg: F, objects: [[own({ key: 'x' })], [own({ key: 'y' })]], nodes: [A, B, D], calls: ONE, steps: [send(0), send(1), run(0), receive(2, 1), run(3)] }
});

emitPrograms('crossfade-no-fallback', ['lib.transition.crossfade.no-fallback'], 'without a counterpart and a fallback the result is undefined; a falsy fallback is returned unchanged', {
	...Object.fromEntries(
		[undefined, null, false, 0, -0, NaN, ''].map((fallback) => [`fallback ${Object.is(fallback, -0) ? '-0' : JSON.stringify(fallback) ?? 'undefined'}${Number.isNaN(fallback) ? ' (NaN)' : ''}`, { arg: [own({ fallback })], objects: [[own({ key: 1 })]], nodes: [A, B], calls: ONE, steps: [send(0, 0), run(0), receive(1, 0), run(2)] }])
	),
	'no property fallback': { arg: [own({ delay: 5 })], objects: [[own({ key: 1, fallback: fn[3] })]], nodes: [A, B], calls: ONE, steps: [send(0, 0), run(0), receive(1, 0), run(2)] }
});

const rect = (/** @type {number} */ left, /** @type {number} */ top, /** @type {number} */ width, /** @type {number} */ height) => ({ left, top, width, height });
/** @type {Flip} */
const base = { style: { transform: 'none', transformOrigin: '0px 0px' }, zooms: ['1'], client: [100, 40], from: rect(30, 40, 100, 40), to: rect(0, 0, 100, 40), params: {}, calls: ONE };
const none = { delay: undefined, duration: undefined, easing: undefined };
emitFlips('flip-config', ['lib.animate.flip.config'], 'flip returns exactly delay, duration, easing and css, with the parameters or 0, Math.sqrt(d) * 120 and cubicOut', [
	{ ...base, params: undefined, omitted: true },
	{ ...base, params: undefined },
	base,
	{ ...base, params: none },
	{ ...base, params: { ...none, delay: 150 } },
	{ ...base, params: { ...none, easing: fn[1] } },
	{ ...base, params: { delay: null, duration: null, easing: null } }
]);
emitFlips('flip-duration', ['lib.animate.flip.duration'], 'a duration function is called once with the length of the translation, the default is Math.sqrt(d) * 120 of it, and another value is used as given', [
	base,
	{ ...base, params: { duration: fn[0] } },
	{ ...base, params: { duration: fn[3] } },
	{ ...base, params: { duration: 250 } },
	{ ...base, params: { duration: 0 } },
	// the length of the translation, not the distance of the rectangles
	{ ...base, client: [200, 80], params: { duration: fn[2] } },
	{ ...base, client: [200, 80] },
	{ ...base, zooms: ['2'], params: { duration: fn[0] } },
	{ ...base, from: base.to, params: { duration: fn[0] } },
	{ ...base, from: base.to }
]);
emitFlips('flip-css', ['lib.animate.flip.css', 'lib.animate.flip.scale'], 'the css of flip is one transform: the base transform at the call, the translation u * dx, u * dy, and the scale t + u * from / to on each axis', [
	{ ...base, calls: TU },
	{ ...base, style: { transform: 'rotate(10deg) scale(2)', transformOrigin: '0px 0px' }, calls: TU },
	{ ...base, from: rect(0, 0, 50, 160), calls: TU },
	{ ...base, from: rect(5, 6, 25, 30), to: rect(1, 2, 200, 10), style: { transform: 'matrix(1, 0, 0, 1, 10, 20)', transformOrigin: '50px 20px' }, calls: TU }
]);
const U1 = /** @type {Array<[number, number]>} */ ([[0, 1], [0.5, 1]]);
emitFlips('flip-translate', ['lib.animate.flip.translate'], 'at u = 1 the translation is the distance of the transform origins in the two rectangles, times the client size over the size of the new rectangle', [
	{ ...base, calls: U1 },
	{ ...base, style: { transform: 'none', transformOrigin: '50px 20px' }, from: rect(30, 40, 200, 10), calls: U1 },
	{ ...base, style: { transform: 'none', transformOrigin: '100px 0px' }, from: rect(-30, 4.5, 50, 80), calls: U1 },
	{ ...base, client: [50, 80], style: { transform: 'none', transformOrigin: '10px 60px' }, from: rect(30, 40, 200, 10), calls: U1 },
	{ ...base, style: { transform: 'none', transformOrigin: '25px 10px 7px' }, from: rect(30, 40, 200, 10), calls: U1 }
]);
const moved = { ...base, style: { transform: 'none', transformOrigin: '50px 20px' }, from: rect(30, 40, 200, 10), calls: ONE };
emitFlips('flip-zoom', ['lib.animate.flip.zoom'], 'the translation is divided by the effective zoom, which is currentCSSZoom if the element has it, and otherwise the product of the computed zooms of the element and its ancestors', [
	{ ...moved, zooms: ['2'] },
	{ ...moved, zooms: ['0.5'] },
	{ ...moved, zooms: ['1', '4'] },
	{ ...moved, zooms: ['2', '1', '1.25', '3'] },
	{ ...moved, current: 4 },
	{ ...moved, zooms: ['2', '3'], current: 5 },
	{ ...moved, zooms: ['2'], current: 1 }
]);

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
