#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-06-props-11 from the Lean model of
// formal/lean/SvelteElements/Pkg06Props11*.lean: `$host()` in every instance of a program (Annex D.12).
//
//   node tools/lean-packages/06-props-11.js [--check] [--model "<command>"]
//
// A scenario has classes (components compiled as custom elements, with the components of their
// templates) and steps. The model gives, after every step, the value of `$host()` in every live
// instance, and the value that each statement of a script, effect or teardown got.
// A `page` test creates elements and applications of the classes in the browser. An `entry` test uses
// a class as main.svelte, so the harness mounts, renders and hydrates it; every mode is a run of the
// model. The `hydrate-recover` test hydrates targets whose content does not fit, or whose component throws.
// The scenarios in `PAGES` and `ENTRIES` each aim at some instances; the others are random.
// Every component also calls `$props()`: without it the reference throws in production, which
// `06-props/host-only-rune` tests (Annex F, sec-annex-f-host).
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-06-props-11).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '06-props-11';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_PAGES = 5;

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/* ------------------------------------------------------------------ scenarios */

/** A component `file` with the attributes `args` at its place. The same file can be used again with
 *  the same definition. `legacy` components evaluate no `$host()`: the rune would make them runes. */
const comp = (file, args, script, ...body) => ({ comp: { file, args, script, body } });
const legacy = (file, args, ...body) => ({ comp: { file, args, script: [], body, legacy: true } });
const slotOf = (s, ...alts) => ({ slot: { s, alts } });
const lit = (n, v) => ({ lit: [n, 's:' + v] });
const pass = (n, m) => ({ pass: [n, m] });
const rest = (...named) => ({ rest: named });
const dollar = { dollar: true };
const dollarRest = (...named) => ({ dollarRest: named });

const [flush, tick, settle] = ['flush', 'tick', 'settle'].map((op) => ({ op }));
const element = (cls, el) => ({ op: 'element', class: cls, el });
const mount = (cls, ...props) => ({ op: 'mount', class: cls, props: props.map(([n, v]) => [n, 's:' + v]) });
const on = (unit, op, more = {}) => ({ op, unit, ...more });
const connect = (u) => on(u, 'connect');
const disconnect = (u) => on(u, 'disconnect');
const attr = (u, name, value) => on(u, 'setAttr', { name, value });
const prop = (u, name, value) => on(u, 'setProp', { name, value: 's:' + value });
const key = (u, value, app) => on(u, 'key', { k: 0, ...(value === null ? {} : { value }), ...(app ? { app } : {}) });
const unmount = (u) => on(u, 'unmount', { app: true });
/** A step of the model only: in the browser it is part of the step before. */
const auto = (s) => ({ ...s, auto: true });

const ALL = [['log'], ['pre'], ['effect', true], ['onMount', true], ['onDestroy']];
const SOME = [['log'], ['effect', true], ['onDestroy']];

const PAGES = [
	{
		// two elements of one class: each instance has its own element; the children get none, with a
		// spread of the rest element, below another child, and in a branch created later
		name: 'shadow',
		spec: ['host.value', 'host.not-custom-element'],
		classes: [
			{
				shadow: true,
				declared: ['a'],
				script: ALL,
				body: [
					comp('A', [lit('x', '1'), rest('a')], ALL, comp('B', [rest()], SOME)),
					slotOf(0, comp('C', [rest('a'), pass('a', 'a')], ALL), comp('D', [], SOME))
				]
			}
		],
		steps: [
			element(0, 0),
			element(0, 1),
			attr(0, 'a', 'v'),
			connect(0),
			settle,
			connect(1),
			settle,
			key(0, 0),
			flush,
			key(1, 1),
			flush,
			prop(0, 'a', 'w'),
			settle,
			key(0, 1),
			flush,
			disconnect(0),
			settle,
			connect(0),
			settle,
			disconnect(1),
			settle
		]
	},
	{
		// without a shadow root: during the creation (tick), at the first flush, after a move
		name: 'no-shadow',
		spec: ['host.value'],
		classes: [
			{ script: ALL, keys0: { 0: 0 }, body: [slotOf(0, comp('A', [rest()], ALL)), comp('B', [lit('a', 'x')], [['log'], ['pre']])] }
		],
		steps: [element(0, 5), connect(0), tick, flush, disconnect(0), connect(0), settle, key(0, null), disconnect(0), settle, connect(0), tick, settle]
	},
	{
		// the same class as an element and as an application, next to each other
		name: 'mount',
		spec: ['host.not-custom-element', 'host.value'],
		classes: [
			{
				shadow: true,
				declared: ['a'],
				script: ALL,
				keys0: { 0: 1 },
				body: [comp('A', [rest('a'), pass('b', 'a')], ALL), slotOf(0, comp('B', [], ALL), comp('C', [rest('a')], SOME))]
			}
		],
		steps: [
			mount(0, ['a', 'x'], ['b', 'y']),
			flush,
			element(0, 0),
			connect(1),
			settle,
			mount(0),
			settle,
			key(0, 0, true),
			flush,
			key(1, 0),
			key(2, null, true),
			flush,
			unmount(0),
			disconnect(1),
			settle,
			unmount(2)
		]
	},
	{
		// hosted legacy components pass $$props and $$restProps to runes components
		name: 'legacy-parent',
		spec: ['host.not-custom-element'],
		classes: [
			{ shadow: true, legacy: true, declared: ['a'], script: [], body: [comp('A', [dollar], ALL), comp('B', [dollarRest('a')], ALL)] },
			{ script: SOME, body: [legacy('L', [rest()], comp('A', [dollar], ALL)), comp('C', [rest(), lit('b', '1')], SOME)] }
		],
		steps: [element(0, 0), attr(0, 'a', 'v'), connect(0), settle, element(1, 1), connect(1), settle, disconnect(0), disconnect(1), settle]
	},
	{
		// a component whose template contains itself: only the outer instance is hosted
		name: 'self',
		spec: ['host.value', 'host.not-custom-element'],
		classes: [{ script: ALL, body: [slotOf(0, comp('R0', [rest()], ALL, slotOf(9)))] }],
		steps: [element(0, 0), connect(0), settle, key(0, 0), flush, disconnect(0), settle]
	},
	{
		// a custom element in the template of a hosted component has its own host
		name: 'nested',
		spec: ['host.value', 'host.not-custom-element'],
		classes: [
			{ shadow: true, script: SOME, body: [comp('A', [rest()], SOME)], embed: [1, 1] },
			{ script: SOME, body: [comp('B', [rest()], SOME)] }
		],
		steps: [
			element(0, 0),
			connect(0),
			settle,
			auto(element(1, 1)),
			auto(connect(1)),
			auto(settle),
			disconnect(0),
			auto(disconnect(1)),
			settle
		]
	},
	{
		// the scripts of a creation that throws ran with the element; the next creation succeeds
		name: 'creation-throws',
		spec: ['host.value', 'host.not-custom-element'],
		classes: [{ shadow: true, script: ALL, fails: ['template'], body: [comp('A', [rest()], ALL)] }],
		steps: [element(0, 0), connect(0), settle, disconnect(0), settle, connect(0), settle]
	}
];

/** Classes that are the entry of the test, and steps after its creation by the harness. */
const ENTRIES = [
	{
		name: 'entry-children',
		spec: ['host.not-custom-element'],
		props: [['a', 'x']],
		cls: {
			shadow: true,
			declared: ['a'],
			script: ALL,
			keys0: { 0: 1 },
			body: [
				comp('A', [rest('a'), pass('b', 'a')], ALL, comp('B', [rest()], ALL)),
				slotOf(0, comp('C', [], ALL), comp('D', [rest('a')], ALL)),
				legacy('L', [rest('a')], comp('E', [dollarRest()], SOME))
			]
		},
		steps: []
	},
	{
		// the entry is also the component of an element on the same page
		name: 'entry-and-element',
		spec: ['host.not-custom-element', 'host.value'],
		props: [],
		cls: { script: ALL, body: [comp('A', [rest()], ALL)] },
		steps: [element(0, 3), connect(1), settle, disconnect(1), settle]
	}
];

/** Calls of `hydrate` and `mount` that fail, or recover (sec-hydrate). `plan` is what the root does in
 *  the attempts of the call: 'user' and 'svelte' throw in the template (a user exception, a Svelte
 *  runtime error), 'script' throws at the start of the script. `dom` is the content of the target: 'fits'
 *  (a server output), 'none' (empty), 'trailing' (a text after the last component, which is noticed when
 *  every script has run) or 'missing' (no elements of the root, noticed when the script of the root
 *  has run). */
const HYDRATE = {
	name: 'hydrate-recover',
	spec: ['host.not-custom-element'],
	props: [['a', 'x']],
	cls: { plan: true, shadow: true, declared: ['a'], script: ALL, keys0: { 0: 1 }, body: [slotOf(0, comp('B', [], SOME), comp('C', [rest('a')], ALL)), comp('A', [rest('a'), pass('b', 'a')], ALL)] },
	calls: [
		{ dom: 'fits', plan: [] },
		{ dom: 'none', plan: [] },
		{ dom: 'trailing', plan: [] },
		{ dom: 'missing', plan: [] },
		{ dom: 'fits', plan: ['user'] },
		{ dom: 'fits', plan: ['script'] },
		{ dom: 'trailing', plan: [null, 'user'] },
		{ dom: 'fits', plan: ['user', 'user'] },
		{ dom: 'fits', plan: ['svelte'] },
		{ dom: 'none', plan: [], recover: false },
		{ dom: 'trailing', plan: [], recover: false },
		{ dom: 'fits', plan: ['user'], recover: false },
		{ mount: true, plan: ['user'] },
		{ mount: true, plan: [] }
	]
};

function randomPage(rng) {
	let files = 0;
	const script = () => Array.from({ length: rng.int(2, 4) }, () => rng.pick([['log'], ['pre'], ['effect', rng.chance(0.6)], ['onMount', rng.chance(0.6)], ['onDestroy']]));
	const argsOf = (parentLegacy, declared) => {
		const spread = parentLegacy ? rng.pick([dollar, dollarRest(...declared)]) : rest(...declared);
		const l = [lit('x', '1'), ...(rng.chance(0.8) ? [spread] : []), ...(!parentLegacy && rng.chance(0.4) ? [pass('p', 'a')] : [])];
		return rng.chance(0.5) ? l : l.reverse();
	};
	const node = (depth, parentLegacy, declared) => {
		const file = 'F' + files++;
		const isLegacy = depth > 0 && rng.chance(0.25);
		const body = depth > 0 ? Array.from({ length: isLegacy ? 1 : rng.int(0, 2) }, () => node(depth - 1, isLegacy, [])) : [];
		const as = argsOf(parentLegacy, declared);
		return isLegacy ? legacy(file, as, ...body) : comp(file, as, script(), ...body);
	};
	const cls = () => {
		const isLegacy = rng.chance(0.2);
		const declared = rng.chance(0.5) ? ['a'] : [];
		return {
			shadow: rng.chance(0.5),
			legacy: isLegacy,
			declared,
			script: isLegacy ? [] : script(),
			keys0: { 0: rng.pick([null, 0, 1]) },
			body: [node(2, isLegacy, declared), slotOf(0, node(1, isLegacy, declared), node(0, isLegacy, declared))]
		};
	};
	const classes = [cls(), cls()];
	const steps = [];
	/** @type {Array<{ app: boolean, live: boolean }>} */
	const units = [];
	for (let i = 0; i < 3; i++) {
		const c = rng.int(0, 1);
		if (rng.chance(0.6)) {
			steps.push(element(c, i), attr(i, 'a', 'v'), connect(i), settle);
			units.push({ app: false, live: true });
		} else {
			steps.push(mount(c, ['a', 'x'], ['q', 'z']), rng.pick([flush, settle]));
			units.push({ app: true, live: true });
		}
	}
	for (let i = 0; i < 6; i++) {
		const k = rng.int(0, 2);
		const u = units[k];
		if (!u.live) {
			if (!u.app) {
				steps.push(connect(k), settle);
				u.live = true;
			}
		} else if (rng.chance(0.6)) steps.push(key(k, rng.pick([null, 0, 1]), u.app), rng.pick([flush, settle]));
		else {
			steps.push(...(u.app ? [unmount(k)] : [disconnect(k), settle]));
			u.live = false;
		}
	}
	return { spec: ['host.value', 'host.not-custom-element'], classes, steps };
}

/* ------------------------------------------------------------------ the model */

const CODE = { template: 'state_unsafe_mutation' };

const nodeOf = (n) => (n.comp ? { comp: { args: n.comp.args, script: n.comp.script, body: n.comp.body.map(nodeOf) } } : { slot: { s: n.slot.s, alts: n.slot.alts.map(nodeOf) } });

/** The files of the components that log or show `$host()`, by path. */
function filesOf(cls, file) {
	const map = new Map();
	const walk = (n, at) => {
		if (n.comp) map.set(at.join('.'), n.comp.legacy ? null : n.comp.file);
		(n.comp ? n.comp.body : n.slot.alts).forEach((k, i) => walk(k, [...at, i]));
	};
	walk({ comp: { file, legacy: cls.legacy, body: cls.body } }, []);
	return map;
}

/** Runs the steps: after each one the instances of every unit as [file, host], and the sorted log. */
function run(classes, files, steps, name) {
	const input = {
		classes: classes.map((c) => ({
			shadow: !!c.shadow,
			declared: c.declared ?? [],
			script: c.script,
			body: c.body.map(nodeOf),
			keys0: c.keys0 ?? {},
			fails: (c.fails ?? []).map((w) => w && [w === 'script' ? 'script' : 'template', CODE[w] ?? w])
		})),
		steps
	};
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	const error = out.error ?? out.steps.find((s) => s.error)?.error;
	if (error) throw new Error(name + ': ' + error);
	const unitClass = steps.filter((s) => 'class' in s).map((s) => s.class);
	const show = (h) => (h === null ? 'undefined' : 'e' + h);
	return out.steps.map((s) => ({
		made: s.made,
		units: s.units.map((l, u) => l.map(([p, h]) => [files[unitClass[u]].get(p.join('.')), show(h)]).filter(([f]) => f).map((x) => x.join(' '))),
		log: s.log.map((e) => `${files[unitClass[e.unit]].get(e.path.join('.'))}#${e.stmt} ${e.phase} ${show(e.host)}`).sort()
	}));
}

/* ------------------------------------------------------------------ files */

const HEAD = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of $host()
// (formal/lean/SvelteElements/Pkg06Props11.lean, Annex D.12). Do not edit: regenerate.
`;

const HOST_JS = `/** 'undefined', or the number of the element. */
export const show = (host) => (host === undefined ? 'undefined' : 'e' + host.dataset.el);
`;

/** Adds the source of the component `file` and of the components of its template to `files`. */
function component(files, file, c, tagOf, sourceFile = file) {
	const declared = c.declared ?? [];
	const imports = new Set();
	const keys = [];
	const attrOf = (a) => {
		if (a.lit) return ` ${a.lit[0]}="${a.lit[1].slice(2)}"`;
		if (a.pass) return ` ${a.pass[0]}={${declared.includes(a.pass[1]) ? a.pass[1] : `rest.${a.pass[1]}`}}`;
		return a.rest ? ' {...rest}' : a.dollar ? ' {...$$props}' : ' {...$$restProps}';
	};
	const markup = (n) => {
		if (n.comp) {
			imports.add(n.comp.file);
			if (n.comp.file !== file) component(files, n.comp.file, n.comp, tagOf);
			return `<${n.comp.file}${n.comp.args.map(attrOf).join('')} />`;
		}
		if (!n.slot.alts.length) return '';
		keys.push(n.slot.s);
		return n.slot.alts.map((t, a) => `${a ? '{:else if' : '{#if'} key${n.slot.s} === ${a}}${markup(t)}`).join('') + '{/if}';
	};
	const body = c.body.map(markup).join('\n');
	const log = (r, phase) => `console.log('${file}#${r} ${phase} ' + show($host()))`;
	const script = c.script.map(([s, cleanup], r) => {
		if (s === 'log') return `${log(r, 'script')};`;
		if (s === 'pre') return `$effect.pre(() => ${log(r, 'script')});`;
		if (s === 'onDestroy') return `onDestroy(() => ${log(r, 'teardown')});`;
		return `${s === 'onMount' ? 'onMount' : '$effect'}(() => {\n\t\t${log(r, 'effect')};${cleanup ? `\n\t\treturn () => ${log(r, 'teardown')};` : ''}\n\t});`;
	});
	const used = ['onDestroy', 'onMount'].filter((f) => c.script.some(([s]) => s === f));
	const lines = [
		...(used.length ? [`import { ${used.join(', ')} } from 'svelte';`] : []),
		...(c.legacy ? [] : [`import { show } from './host.js';`]),
		...(c.plan ? [`import { plan } from './plan.js';`] : []),
		...[...imports].sort().map((f) => `import ${f} from './${f === file ? sourceFile : f}.svelte';`),
		'',
		...(c.fails ? ['const fail = plan[attempts++];'] : []),
		...(c.plan ? ['const fail = plan.shift();', "if (fail === 'script') throw new Error('script');"] : []),
		...(c.legacy ? declared.map((d) => `export let ${d} = undefined;`) : [`let { ${[...declared, '...rest'].join(', ')} } = $props();`]),
		...keys.map((k) => (c.legacy ? `let key${k} = ${c.keys0?.[k] ?? null};` : `let key${k} = $state(${c.keys0?.[k] ?? null});`)),
		...script,
		...(c.fails ? [`let n = $state(0);`, `function finish() {\n\t\tif (fail === 'template') n++;\n\t\treturn '';\n\t}`] : []),
		...(c.plan ? [`let n = $state(0);`, `function finish() {\n\t\tif (fail === 'user') throw new Error('user');\n\t\tif (fail === 'svelte') n++;\n\t\treturn '';\n\t}`] : []),
		...(keys.length ? [`export function setKey(value) {\n\t\tkey${keys[0]} = value;\n\t}`] : [])
	];
	const tag = tagOf(file);
	const options = tag ? `<svelte:options customElement={{ tag: '${tag}'${c.shadow ? '' : `, shadow: 'none'`} }} />\n\n` : '';
	const module = c.fails ? `<script module>\n\tconst plan = ${JSON.stringify(c.fails)};\n\tlet attempts = 0;\n</script>\n\n` : '';
	const own = c.legacy ? '' : `<p onclick={(e) => (e.currentTarget.host = $host())}>${file} {show($host())}</p>\n`;
	const embed = c.embed ? `<${tagOf('R' + c.embed[0])} data-el="${c.embed[1]}"></${tagOf('R' + c.embed[0])}>\n` : '';
	// a block that renders nothing, evaluated after every component
	if (c.plan) {
		files[sourceFile + '.svelte'] = `${options}<script>\n${lines.map((l) => (l ? '\t' + l : '')).join('\n')}\n</script>\n\n${own}${body}\n{#if finish()}never{/if}\n`;
		return;
	}
	files[sourceFile + '.svelte'] = `${options}${module}<script>\n${lines.map((l) => (l ? '\t' + l : '')).join('\n')}\n</script>\n\n${own}${body}${body ? '\n' : ''}${embed}${c.fails ? '{finish()}\n' : ''}`;
}

const NOW = `/** What every live instance below a root shows, in document order; a click asks it again, later. */
function now(assert, root, elements) {
	// the instances of a custom element inside the root are not those of the root
	const own = (p) => p.closest('[data-el]') === (root.dataset?.el ? root : null);
	return [...root.querySelectorAll('p')].filter(own).map((p) => {
		p.host = null;
		p.click();
		const host = p.textContent.split(' ')[1];
		assert.equal(show(p.host), host, 'the handler and the template agree');
		if (p.host !== undefined) assert.ok(elements.includes(p.host), 'the host is the element itself');
		return p.textContent;
	});
}
`;

const table = (rows) => rows.map((r) => '\t[' + r.map((x) => JSON.stringify(x)).join(', ') + ']').join(',\n');

/** The steps of the browser with what the model expects after each: automatic steps of the model
 *  belong to the step before. */
function rowsOf(steps, out, classTag) {
	const rows = [];
	steps.forEach((s, i) => {
		if (s.auto) {
			const last = rows.at(-1);
			last[1] = out[i].units;
			last[2] = [...last[2], ...out[i].log].sort();
			return;
		}
		const more = s.op === 'element' ? [classTag(s.class), s.el] : s.op === 'mount' ? [s.class, Object.fromEntries(s.props.map(([n, v]) => [n, v.slice(2)]))] : s.op === 'key' ? [s.unit, s.value ?? null] : s.op === 'setAttr' ? [s.unit, s.name, s.value] : s.op === 'setProp' ? [s.unit, s.name, s.value.slice(2)] : s.unit === undefined ? [] : [s.unit];
		rows.push([[s.op, ...more], out[i].units, out[i].log]);
	});
	return rows;
}

const ACTIONS = {
	element: `{
				const el = document.createElement(a);
				el.dataset.el = b;
				units.push(el);
			}`,
	mount: 'units.push(props.api.mount(a, b));',
	unmount: 'props.api.unmount(units[a].app);',
	connect: 'document.body.append(units[a]);',
	disconnect: 'units[a].remove();',
	setAttr: 'units[a].setAttribute(b, c);',
	setProp: 'units[a][b] = c;',
	key: '(units[a].app ?? units[a]).setKey(b);',
	flush: 'flushSync();',
	tick: 'await Promise.resolve();',
	settle: 'await new Promise((r) => setTimeout(r, 0));'
};
const actions = (rows) =>
	Object.keys(ACTIONS)
		.filter((o) => rows.some(([[op]]) => op === o))
		.map((o, i) => `\t\t\t${i ? 'else ' : ''}if (op === '${o}') ${ACTIONS[o]}`)
		.join('\n');

/** The loop over the steps of a test; `units` exists already. */
const loop = (rows) => `		let seen = logs.length;
		for (const [i, [[op, a, b, c], instances, log]] of steps.entries()) {
${actions(rows)}
			const at = ' after step ' + i + ' (' + [op, a, b, c].join(' ').trim() + ')';
			const content = (u) => u.shadowRoot ?? u.target ?? u;
			const elements = [...units, ...units.flatMap((u) => [...content(u).querySelectorAll('[data-el]')])];
			const found = elements.map((u) => now(assert, content(u), elements));
			assert.deepEqual(found, instances.slice(0, found.length), '$host() in the live instances' + at);
			assert.ok(instances.slice(found.length).every((l) => l.length === 0), 'instances' + at);
			assert.deepEqual(logs.slice(seen).sort(), log, 'log' + at);
			seen = logs.length;
		}
`;

function pageFiles(id, sc) {
	const tag = (k) => `ce-f-p0611-${id}-${k}`;
	const names = sc.classes.map((c, k) => 'R' + k);
	const out = run(sc.classes, sc.classes.map((c, k) => filesOf(c, names[k])), sc.steps, id);
	const files = { 'host.js': HOST_JS };
	const tagOf = (file) => (names.includes(file) ? tag(names.indexOf(file)) : null);
	sc.classes.forEach((c, k) => component(files, names[k], c, tagOf));
	const rows = rowsOf(sc.steps, out, tag);
	const mounts = sc.steps.some((s) => s.op === 'mount');
	files['main.svelte'] = mounts
		? `<script>\n\timport { mount, unmount } from 'svelte';\n${names.map((n) => `\timport ${n} from './${n}.svelte';\n`).join('')}\n\tlet { api } = $props();\n\n\t// svelte-ignore state_referenced_locally\n\tapi.mount = (k, props) => {\n\t\tconst target = document.createElement('div');\n\t\tdocument.body.append(target);\n\t\treturn { target, app: mount([${names.join(', ')}][k], { target, props }) };\n\t};\n\t// svelte-ignore state_referenced_locally\n\tapi.unmount = unmount;\n</script>\n`
		: `<script>\n${names.map((n) => `\timport './${n}.svelte';\n`).join('')}</script>\n`;
	const error = sc.classes.flatMap((c) => c.fails ?? [])[0];
	files['test.js'] = `${HEAD}import { defineTest } from '#harness';
import { show } from './host.js';

/** The steps, each with what the model computes for the state after it: \`$host()\` in every live
 *  instance of every element and application (component, element), and the statements that ran
 *  (component#statement, phase, element). */
const steps = [
${table(rows)}
];

${NOW}
export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: ${JSON.stringify(`$host() in the instances of custom elements, applications and child components follows the model (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },
${mounts ? '\tprops: { api: {} },\n' : ''}${error ? `\truntimeError: '${CODE[error]}',\n` : ''}
	async test({ assert, flushSync, logs${mounts ? ', props' : ''} }) {
		const units = [];
${loop(rows)}		for (const u of units) (u.target ?? u).remove();
		await new Promise((r) => setTimeout(r, 0));
	}
});
`;
	return files;
}

function entryFiles(id, sc) {
	const tag = `ce-f-p0611-${id}`;
	const map = [filesOf(sc.cls, 'R0')];
	const create = (op) => ({ op, class: 0, props: sc.props.map(([n, v]) => [n, 's:' + v]) });
	const steps = (op) => run([sc.cls], map, [create(op), flush, ...sc.steps], id);
	const client = steps('mount');
	const hydrated = steps('hydrate');
	const server = run([sc.cls], map, [create('server')], id)[0];
	if (JSON.stringify(client) !== JSON.stringify(hydrated)) throw new Error(id + ': mount and hydrate differ');
	const files = { 'host.js': HOST_JS };
	component(files, 'R0', sc.cls, (f) => (f === 'R0' ? tag : null), 'main');
	const later = sc.steps.length > 0;
	const rows = rowsOf(sc.steps, client.slice(2).map((s) => ({ units: s.units.slice(1), log: s.log })), () => tag).map(([[op, a, ...more], ...r]) => [
		[op, ...(typeof a === 'number' ? [a - 1] : a === undefined ? [] : [a]), ...more],
		...r
	]);
	const page = later
		? `/** Steps after the creation, each with \`$host()\` in every live instance of the element, and the
 *  statements that ran. */
const steps = [
${table(rows)}
];

`
		: '';
	files['test.js'] = `${HEAD}import { defineTest } from '#harness';
import { show } from './host.js';

/** \`$host()\` in every instance of the application (component, element). */
const instances = ${JSON.stringify(client[1].units[0])};
/** The statements that ran in the browser and on the server (component#statement, phase, element). */
const created = ${JSON.stringify([...client[0].log, ...client[1].log].sort(), null, '\t')};
const rendered = ${JSON.stringify(server.log, null, '\t')};

${page}${NOW}
export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: ${JSON.stringify(`A component compiled as a custom element, and its children, get undefined from $host() when it is mounted, rendered on the server and hydrated (generated from the Lean model, scenario ${id})`)},
	kind: 'runtime',
	compileOptions: { customElement: true },
	props: ${JSON.stringify(Object.fromEntries(sc.props))},
	html: ${JSON.stringify(client[1].units[0].map((s) => `<p>${s}</p>`).join(' '))},
	ssrHtml: ${JSON.stringify(server.units[0].map((s) => `<p>${s}</p>`).join(' '))},

	testServer({ assert, logs }) {
		assert.deepEqual([...logs].sort(), rendered);
	},

	async test({ target, assert, ${later ? 'flushSync, ' : ''}logs }) {
		assert.deepEqual(now(assert, target, []), instances);
		assert.deepEqual([...logs].sort(), created);
${later ? `\t\tconst units = [];\n${loop(rows)}\t\tassert.deepEqual(now(assert, target, []), instances);\n` : ''}	}
});
`;
	return files;
}

const PLAN_JS = `/** What the next instances of the root do, in order (undefined: nothing). */
export const plan = [];
`;

/** Calls of \`hydrate\` and \`mount\` on targets with the content of the server output, changed or not. */
function hydrateFiles(id, sc) {
	const props = sc.props.map(([n, v]) => [n, 's:' + v]);
	// the model has one class for each call, which differ in the exceptions
	const classes = sc.calls.map((c) => ({ ...sc.cls, fails: c.plan }));
	const map = classes.map((c) => filesOf(c, 'R0'));
	const all = (n) => n.comp.script.filter(([s]) => s === 'log' || s === 'pre').length;
	const shown = sc.cls.body.map((n) => (n.slot ? n.slot.alts[sc.cls.keys0[n.slot.s]] : n));
	const mine = all({ comp: sc.cls });
	const doms = { fits: 'fits', none: 'none', missing: mine, trailing: mine + shown.map(all).reduce((a, b) => a + b, 0) };
	const steps = sc.calls.flatMap((c, k) => [
		{ op: c.mount ? 'mount' : 'hydrate', class: k, props, dom: doms[c.dom], recover: c.recover ?? true, svelteError: c.plan[0] === 'svelte' },
		settle
	]);
	const out = run(classes, map, steps, id);
	const made = out.at(-1).made;
	const later = sc.calls.flatMap((c, k) => (made[k] ? [key(k, 0, true), flush, unmount(k)] : []));
	const rest = run(classes, map, [...steps, ...later], id);
	const rows = sc.calls.map((c, k) => [c.mount ? 'mount' : c.dom, c.recover ?? true, c.plan, made[k], rest[2 * k + 1].units[k], [...rest[2 * k].log, ...rest[2 * k + 1].log].sort()]);
	const after = [];
	for (let i = steps.length, k = 0; k < sc.calls.length; k++) {
		if (!made[k]) continue;
		after.push([k, rest[i + 1].units[k], [...rest[i].log, ...rest[i + 1].log].sort(), rest[i + 2].log]);
		i += 3;
	}
	const files = { 'host.js': HOST_JS, 'plan.js': PLAN_JS };
	component(files, 'R0', sc.cls, (f) => (f === 'R0' ? `ce-f-p0611-${id}` : null));
	files['main.svelte'] = `<script>
	import { hydrate, mount, unmount } from 'svelte';
	import R0 from './R0.svelte';
	import { plan } from './plan.js';

	export const api = { hydrate, mount, unmount, R0, plan };
</script>

<R0 />
`;
	files['test.js'] = `${HEAD}import { defineTest } from '#harness';
import { show } from './host.js';

/** Calls: the content of the target (or \`mount\`), the option \`recover\`, what the root throws in its
 *  attempts; and what the model computes: whether the call returns an application, \`$host()\` in its
 *  live instances, and the statements that ran, in the failed attempts too. */
const calls = [
${table(rows)}
];

/** For the applications: the instances after a branch changed, the statements that ran, and those of
 *  \`unmount\`. */
const after = [
${table(after)}
];

${NOW}
export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: "$host() is undefined in every instance of the applications that hydrate and mount create, also in the attempts that fail and in the mount after a failed hydration (generated from the Lean model, scenario ${id}; hydrate only: needs the server output in the target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { customElement: true },
	runtimeWarnings: ${JSON.stringify(sc.calls.filter((c) => c.dom === 'trailing').map(() => 'hydration_mismatch'))},

	async test({ target, assert, flushSync, logs, instance }) {
		const { api } = instance;
		const output = target.innerHTML;
		const end = output.lastIndexOf('<!--]-->');
		assert.ok(end > 0, 'the end marker');
		const content = {
			fits: output,
			none: '',
			mount: '',
			trailing: output.slice(0, end) + 'tail' + output.slice(end),
			missing: output.slice(0, output.indexOf('<p>')) + output.slice(end)
		};
		await new Promise((r) => setTimeout(r, 0));
		let seen = logs.length;
		const since = () => {
			const l = logs.slice(seen).sort();
			seen = logs.length;
			return l;
		};
		const apps = [];
		for (const [k, [dom, recover, plan, made, instances, log]] of calls.entries()) {
			const at = ' of call ' + k + ' (' + [dom, recover, plan].join(' ') + ')';
			const target = document.createElement('div');
			target.innerHTML = content[dom];
			document.body.append(target);
			api.plan.splice(0, Infinity, ...plan);
			let app = null;
			const props = ${JSON.stringify(Object.fromEntries(sc.props))};
			try {
				app = dom === 'mount' ? api.mount(api.R0, { target, props }) : api.hydrate(api.R0, { target, props, recover });
			} catch {
				// the content of the target is implementation-defined
				target.remove();
			}
			assert.equal(app !== null, made, 'the result' + at);
			await new Promise((r) => setTimeout(r, 0));
			assert.deepEqual(since(), log, 'log' + at);
			if (app) assert.deepEqual(now(assert, target, []), instances, '$host() in the instances' + at);
			apps.push({ app, target });
		}
		for (const [k, instances, log, end] of after) {
			const { app, target } = apps[k];
			app.setKey(0);
			flushSync();
			assert.deepEqual(now(assert, target, []), instances, 'later instances of call ' + k);
			assert.deepEqual(since(), log, 'later log of call ' + k);
			api.unmount(app);
			assert.deepEqual(since(), end, 'unmount of call ' + k);
			target.remove();
		}
	}
});
`;
	return files;
}

/* ------------------------------------------------------------------ output */

/** @type {Map<string, string>} */
const files = new Map();
const add = (name, fs_) => {
	for (const [f, text] of Object.entries(fs_)) files.set(`${name}/${f}`, text);
};
for (const sc of PAGES) add(sc.name, pageFiles(sc.name, sc));
add(HYDRATE.name, hydrateFiles(HYDRATE.name, HYDRATE));
for (const sc of ENTRIES) add(sc.name, entryFiles(sc.name, sc));
for (let i = 0; i < RANDOM_PAGES; i++) add('random-' + i, pageFiles('random-' + i, randomPage(rngOf(7100 + i))));

if (check) {
	const old = new Map();
	const walk = (dir) => {
		for (const e of fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }) : []) {
			const p = path.join(dir, e.name);
			if (e.isDirectory()) walk(p);
			else old.set(path.relative(outDir, p), fs.readFileSync(p, 'utf8'));
		}
	};
	walk(outDir);
	const bad = [...new Set([...files.keys(), ...old.keys()])].filter((f) => files.get(f) !== old.get(f));
	if (bad.length) {
		console.error(`90-formal-pkg-${KEY}: out of date: ${bad.join(', ')}`);
		process.exit(1);
	}
	console.log(`90-formal-pkg-${KEY}: up to date`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), text);
	}
	console.log(`90-formal-pkg-${KEY}: ${new Set([...files.keys()].map((f) => f.split('/')[0])).size} tests`);
}
