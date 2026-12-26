#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-08) for the lifecycle callbacks and the
 * state of component instances (chapter 15, sec-lifecycle, sec-component-mount, sec-component-instantiation).
 *
 * A case is a list of events of a page: `mount` and `unmount` of a program of the Lean model (`Tmpl` of
 * formal/lean/SvelteRender/Pkg15Components08.lean), event handlers that read and write the state of an
 * instance, flushes, and the end of outros. `svelte-model lifecycle-run` gives the log and the nodes in the
 * document after each event; this script writes the same program as components, with one button for each event
 * that is not a flush, so that the log is also compared directly after `mount`, a handler or `unmount` returns.
 *
 *   node tools/lean-packages/15-components-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-08';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs: the JSON of the model -------------------------------------------------------------

/** @typedef {any} Op @typedef {any} Stmt @typedef {any} Dir @typedef {any} Node @typedef {any} Event */
/** @typedef {'undefined' | 'number' | 'promise' | 'func'} Ret */
/** @typedef {{ script: Stmt[], body: Node[] }} C */

/** `console.log` of the variable i @param {number} i @returns {Op} */
const read = (i) => ({ read: { i } });
/** xi = v @param {number} i @param {number} v @returns {Op} */
const write = (i, v) => ({ write: { i, v } });
/** xi += 1 @param {number} i @returns {Op} */
const inc = (i) => ({ inc: { i } });

/** @param {number} v @returns {Stmt} */
const state = (v) => ({ state: { v } });
/** @param {number} k @returns {Stmt} */
const prop = (k) => ({ prop: { k } });
/** @param {Op[]} ops @returns {Stmt} */
const now = (...ops) => ({ now: { ops } });
/** @param {Ret} ret @param {Op[]} body @returns {Stmt} */
const onMount = (ret, ...body) => ({ onMount: { body, ret } });
/** @type {Stmt} */
const onDestroy = 'onDestroy';
/** @param {Ret} ret @param {Op[]} body @returns {Stmt} */
const effect = (ret, ...body) => ({ effect: { body, ret } });
/** @param {Ret} ret @param {Op[]} body @returns {Dir} */
const action = (ret, ...body) => ({ attach: false, body, ret });
/** @param {Ret} ret @param {Op[]} body @returns {Dir} */
const attach = (ret, ...body) => ({ attach: true, body, ret });

/** @param {C} c @param {number[]} props @returns {Node} */
const comp = (c, ...props) => ({ comp: { props, script: c.script, body: c.body } });
/** @param {Dir[]} dirs @returns {Node} */
const el = (...dirs) => ({ el: { fade: false, dirs } });
/** An element with a local outro. @param {Dir[]} dirs @returns {Node} */
const fading = (...dirs) => ({ el: { fade: true, dirs } });
/** @param {number} i @param {Node[]} thens @param {Node[]} elses @returns {Node} */
const iff = (i, thens, elses = []) => ({ iff: { i, thens, elses } });

/** @param {C} c @param {number[]} props @returns {Event} */
const mount = (c, ...props) => ({ mount: { props, script: c.script, body: c.body } });
/** @param {number} k @param {boolean} outro @returns {Event} */
const unmount = (k, outro = false) => ({ unmount: { k, outro } });
/** An event handler of the instance at a place. @param {string} at @param {Op[]} ops @returns {Event} */
const act = (at, ...ops) => ({ act: { path: at.split('.').map(Number), ops } });
const flush = 'flush';
const finish = 'finish';

/** @typedef {{ name: string, spec: string[], description: string, events: Event[] }} Case */

/** Every kind of callback, each with a teardown. @type {C} */
const ALL = {
	script: [state(5), onMount('func', read(0)), onDestroy, effect('func', read(0))],
	body: [el(action('func', read(0)), attach('func', read(0)))]
};
/** A component that logs its creation and its destruction. @type {C} */
const LEAF = { script: [onMount('func'), onDestroy], body: [] };
/** The same with an element, and one in a block. @type {C} */
const TREE = { script: [state(1), onMount('func'), onDestroy, effect('func')], body: [el(), iff(0, [el(action('func')), iff(0, [el()])]), el()] };

/** @type {Case[]} */
const cases = [
	{
		name: 'mount-runs-no-callback',
		spec: ['component.mount.effects-deferred', 'lifecycle.onmount.timing'],
		description: 'When mount returns, the nodes of the instances are in the document and no $effect, onMount callback, action or attachment has run, of the root, of a child or of content in a block; the next flush runs each once, while its node is in the document',
		events: [mount({ script: [state(1), now(read(0)), ...ALL.script], body: [comp(ALL), iff(0, [comp(ALL), el(attach('func'))]), ...ALL.body] }), flush, flush, unmount(0)]
	},
	{
		name: 'returned-values',
		spec: ['lifecycle.onmount.cleanup'],
		description: 'A function that an onMount callback returns is called when the instance is destroyed; undefined, a number, and the promise of an async callback that resolves to a function are ignored; the same holds for $effect, attachments and the destroy method of actions',
		events: [
			mount({
				script: /** @type {Ret[]} */ (['undefined', 'number', 'promise', 'func']).flatMap((r) => [onMount(r), effect(r)]),
				body: /** @type {Ret[]} */ (['undefined', 'number', 'promise', 'func']).map((r) => el(action(r), attach(r)))
			}),
			flush,
			unmount(0)
		]
	},
	{
		name: 'onmount-untracked',
		spec: ['lifecycle.onmount.untracked'],
		description: 'An onMount callback and an action that read state do not run again when the state changes, also when the callback writes it, while a $effect and an attachment that read it do; the callbacks of the child do not run again either',
		events: [
			mount({
				script: [state(1), state(2), onMount('func', read(0), inc(0), read(0)), onMount('promise', read(1)), effect('func', read(0), read(1))],
				body: [el(action('func', read(0)), attach('func', read(0))), comp({ script: [prop(0), onMount('undefined', read(0), write(0, 7)), effect('undefined', read(0))], body: [] }, 3)]
			}),
			flush,
			act('0', inc(0)),
			flush,
			act('0', inc(1), inc(0)),
			act('0.1', inc(0)),
			flush,
			unmount(0)
		]
	},
	{
		name: 'destroyed-before-flush',
		spec: ['lifecycle.ondestroy', 'lifecycle.onmount.untracked'],
		description: 'If an instance is destroyed before the flush that would run its onMount callback, by unmount or by a block that switches first, neither this callback nor its onDestroy callback is ever called; those of the instances that stay are',
		events: [
			mount({ script: [...LEAF.script], body: [comp(LEAF)] }),
			unmount(0),
			flush,
			mount({ script: [state(1), ...LEAF.script], body: [comp(LEAF), iff(0, [comp(LEAF), iff(0, [comp(LEAF)])], [comp(LEAF)])] }),
			act('1', write(0, 0)),
			flush,
			unmount(1),
			unmount(1),
			flush
		]
	},
	{
		name: 'destroyed-after-removal',
		spec: ['lifecycle.ondestroy.after-removal', 'lifecycle.ondestroy', 'lifecycle.onmount.cleanup'],
		description: 'When a block switches or a tree is unmounted, the onDestroy callbacks and onMount cleanups of all instances in it run once, and find their nodes removed from the document; other instances are not affected',
		events: [
			mount({ script: [state(1), state(1), ...LEAF.script], body: [comp(LEAF), iff(0, [comp({ ...LEAF, body: [comp(TREE)] }), iff(1, [comp(TREE)])], [comp(ALL)]), comp(LEAF)] }),
			flush,
			act('0', write(1, 0)),
			flush,
			act('0', write(1, 1)),
			flush,
			act('0', write(0, 0)),
			flush,
			unmount(0)
		]
	},
	{
		name: 'destroyed-after-outro',
		spec: ['lifecycle.ondestroy.after-removal', 'lifecycle.ondestroy'],
		description: 'While the outro of a branch or of an unmounted tree plays, its instances stay in the document and nothing is called; when it ends, the nodes are removed and then the onDestroy callbacks and onMount cleanups run; a branch that is selected again keeps its instances',
		events: [
			mount({ script: [state(1), ...LEAF.script], body: [fading(), iff(0, [fading(action('func')), comp({ ...LEAF, body: [comp(TREE)] })])] }),
			flush,
			act('0', write(0, 0)),
			flush,
			act('0', write(0, 1)),
			flush,
			act('0', write(0, 0)),
			flush,
			finish,
			act('0', write(0, 1)),
			flush,
			unmount(0, true),
			flush,
			finish
		]
	},
	{
		name: 'callback-shows-instance',
		spec: ['lifecycle.onmount.timing', 'lifecycle.onmount.untracked'],
		description: 'An instance that an onMount callback shows by a change of state is created right after this callback, and its own onMount callbacks run in the same flush, after the remaining callbacks, when all of its nodes are in the document',
		events: [
			mount({
				script: [state(0), state(1), onMount('func', write(0, 1)), effect('func', read(0))],
				body: [iff(0, [comp({ script: [state(4), now(read(0)), onMount('func', read(0)), onDestroy], body: [el(), comp(TREE)] })]), iff(1, [comp(TREE)])]
			}),
			flush,
			act('0', write(0, 0)),
			flush
		]
	},
	{
		name: 'callback-hides-instance',
		spec: ['lifecycle.onmount.untracked', 'lifecycle.ondestroy'],
		description: 'An action hides an instance whose onMount callback would run later in the same flush: this callback and the onDestroy callback are never called, and the instance that is shown instead is mounted by the flush',
		events: [
			mount({ script: [state(1), ...LEAF.script], body: [el(action('func', write(0, 0))), iff(0, [comp(LEAF)], [comp(LEAF)]), comp(LEAF)] }),
			flush,
			act('0', write(0, 1)),
			flush
		]
	},
	(() => {
		/** @type {C} */
		const counter = { script: [state(10), prop(0), onMount('func', read(0), read(1)), effect('func', read(0), read(1))], body: [el(attach('undefined', read(1)))] };
		return {
			name: 'instances-own-state',
			spec: ['component.instance.independent'],
			description: 'Elements of the same component, also in a block, and a second tree of it, have their own state, props and effects: a write by one instance changes what that instance reads and runs its effects only, and an instance that is created again starts with the initial values',
			events: [
				mount({ script: [state(1)], body: [comp(counter, 1), comp(counter, 2), iff(0, [comp(counter, 3)])] }),
				mount(counter, 4),
				flush,
				act('0.0', inc(0), write(1, 8)),
				act('0.1', read(0), read(1)),
				act('0.2.0.0', inc(0), inc(0)),
				flush,
				act('1', read(0), read(1), inc(1)),
				act('0', write(0, 0)),
				flush,
				act('0', write(0, 1)),
				flush,
				act('0.0', read(0), read(1)),
				act('0.1', read(0), read(1)),
				act('0.2.0.0', read(0), read(1))
			]
		};
	})()
];

// ---- random programs -----------------------------------------------------------------------------

/** @param {number} seed */
function random(seed) {
	let s = seed * 2654435761;
	const next = () => {
		s = (s + 0x6d2b79f5) | 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const below = (/** @type {number} */ n) => Math.floor(next() * n);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[below(xs.length)];
	return { below, pick };
}

/** Every component has the variables x0 (a prop), x1 and x2. A tracked callback writes only variables with a
 * higher number than those that it reads, so that every flush ends. @param {number} seed @returns {Event[]} */
function randomEvents(seed) {
	const { below, pick } = random(seed);
	const ret = () => pick(/** @type {Ret[]} */ (['undefined', 'number', 'promise', 'func', 'func', 'func']));
	const once = () => Array.from({ length: below(3) }, () => pick([() => read(below(3)), () => write(below(3), below(2)), () => inc(below(3))])());
	const tracked = () => {
		const i = below(3);
		return [read(i), ...(i < 2 && below(3) === 0 ? [write(i + 1 + below(2 - i), below(2))] : [])];
	};
	const statement = () => pick([() => onMount(ret(), ...once()), () => onMount(ret(), ...once()), () => onDestroy, () => effect(ret(), ...tracked()), () => now(...once())])();
	const directive = () => pick([() => action(ret(), ...once()), () => attach(ret(), ...tracked())])();
	/** @type {C[]} */
	const pool = [];
	/** @param {number} depth @returns {Node[]} */
	const nodes = (depth) =>
		Array.from({ length: 1 + below(2) }, () =>
			pick([
				() => (below(3) ? el : fading)(...Array.from({ length: below(3) }, directive)),
				() => (pool.length ? comp(pick(pool), below(2)) : el(directive())),
				() => (pool.length ? comp(pick(pool), below(2)) : el(directive())),
				() => (depth > 0 ? iff(below(3), nodes(depth - 1), below(2) ? nodes(depth - 1) : []) : el(directive())),
				() => (depth > 0 ? iff(below(3), nodes(depth - 1)) : el(directive()))
			])()
		);
	for (let i = 0; i < 3; i++) {
		pool.push({ script: [prop(0), state(below(2)), state(below(2)), ...Array.from({ length: 1 + below(3) }, statement)], body: nodes(i === 0 ? 0 : 2) });
	}
	/** @type {Event[]} */
	const events = [mount(pool[2], 1)];
	for (let i = 0; i < 7; i++) {
		events.push(...pick([
			() => [act('0', write(below(3), below(2)))],
			() => [act('0', write(below(3), below(2)), inc(below(3)))],
			() => [act('0', write(below(3), below(2))), flush, finish]
		])());
		if (below(4)) events.push(flush);
	}
	events.push(unmount(0, below(2) === 0), flush, finish);
	return events;
}

const EVERY = ['lifecycle.onmount.timing', 'lifecycle.onmount.cleanup', 'lifecycle.onmount.untracked', 'lifecycle.ondestroy', 'lifecycle.ondestroy.after-removal', 'component.mount.effects-deferred', 'component.instance.independent'];
const RANDOM = Number(process.env.RANDOM_CASES ?? 10);
for (let i = 0; i < RANDOM; i++) {
	cases.push({
		name: `random-${i}`,
		spec: EVERY,
		description: 'A random tree of components with callbacks that read and write state, blocks, outros and event handlers',
		events: randomEvents(500 + i)
	});
}

// ---- the model -----------------------------------------------------------------------------------

/** @type {Array<Array<{ log: any[], doc: number[][] }>>} */
const answers = JSON.parse(execFileSync(BIN, ['lifecycle-run'], { input: JSON.stringify(cases.map((c) => c.events)), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** A line of the log. For a callback, the model says whether all nodes of its instance are in the document (the marker
 * and the elements that are in no block); for a teardown, whether any of them, also in a block, still is. @param {any[]} l */
function line([what, at, i, v]) {
	const place = at.join('.');
	if (what === 'read') return `${place}: x${i} is ${v}`;
	if (what === 'run') return `${place}: callback ${i}, ${v ? 'in the document' : 'incomplete'}`;
	return `${place}: teardown ${i}, ${v ? 'not removed' : 'removed'}`;
}

// ---- the files -----------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/15-components-08.js from the Lean model\n// (formal/lean/SvelteRender/Pkg15Components08*.lean, Annex D). Do not edit: regenerate.\n`;

const PAGE = `/** The variables of the newest instance at each place. */
export const instances = new Map();

const shown = (id) => document.getElementById(id) !== null;

/** The callback \`i\` of the instance or element \`at\` runs. \`own\`: the elements of the instance that are in no block. */
export function callback(at, i, own = []) {
	console.log(\`\${at}: callback \${i}, \${[at, ...own.map((p) => at + p)].every(shown) ? 'in the document' : 'incomplete'}\`);
}

/** The teardown of this callback runs. \`own\`: all elements of the instance, also those in blocks. */
export function teardown(at, i, own = []) {
	console.log(\`\${at}: teardown \${i}, \${[at, ...own.map((p) => at + p)].some(shown) ? 'not removed' : 'removed'}\`);
}

/** The variable \`i\` of the instance \`at\` has been read. */
export function read(at, i, value) {
	console.log(\`\${at}: x\${i} is \${value}\`);
}

/** An action whose function is given. */
export function run(node, fn) {
	return fn();
}

export const slow = () => ({ duration: 100, css: () => '' });
`;

/** @type {Map<string, string>} */
const files = new Map();

/** @param {Op[]} ops @returns {string[]} */
const opsCode = (ops) =>
	ops.map((op) => (op.read ? `read(at, ${op.read.i}, x${op.read.i});` : op.write ? `x${op.write.i} = ${op.write.v};` : `x${op.inc.i} += 1;`));

/** The places of the elements of a template, relative to its instance. @param {Node[]} ns @param {boolean} blocks @param {string} at @returns {string[]} */
const elements = (ns, blocks, at = '') =>
	ns.flatMap((n, j) => {
		if (n.el) return [`${at}.${j}`];
		return n.iff && blocks ? [...elements(n.iff.thens, true, `${at}.${j}.0`), ...elements(n.iff.elses, true, `${at}.${j}.1`)] : [];
	});

/** The last argument of `callback` and `teardown`. @param {string[]} places */
const ownCode = (places) => (places.length ? `, [${places.map((p) => `'${p}'`).join(', ')}]` : '');

/** The lines of a callback. @param {Op[]} body @param {Ret} ret @param {string} at @param {number} i @param {boolean} isAction @param {Set<string>} page @param {Node[]} own The template of the instance. */
function callbackCode(body, ret, at, i, isAction, page, own = []) {
	page.add('callback');
	const lines = [`callback(${at}, ${i}${ownCode(elements(own, false))});`, ...opsCode(body)];
	if (ret === 'number') lines.push('return 1;');
	if (ret === 'func' || ret === 'promise') {
		page.add('teardown');
		const fn = `() => teardown(${at}, ${i}${ownCode(elements(own, true))})`;
		lines.push(isAction ? `return { destroy: ${fn} };` : `return ${fn};`);
	}
	return [`${ret === 'promise' ? 'async ' : ''}() => {`, ...lines.map((l) => `\t${l}`), '}'];
}

cases.forEach((t, c) => {
	/** The components, by their source. @type {Map<string, string>} */
	const names = new Map();

	/** The name of the file of a component. @param {Stmt[]} script @param {Node[]} body @returns {string} */
	function component(script, body) {
		const key = JSON.stringify([script, body]);
		const known = names.get(key);
		if (known) return known;
		const name = `C${names.size}`;
		names.set(key, name);

		const svelte = new Set();
		const page = new Set(['instances']);
		const imports = new Set();
		/** @type {string[]} */
		const props = ['at'];
		/** @type {string[]} */
		const lines = [];
		let vars = 0;
		script.forEach((s, r) => {
			const [kind, a] = typeof s === 'string' ? [s, {}] : Object.entries(s)[0];
			const wrap = (/** @type {string} */ f, /** @type {string[]} */ cb) => [`${f}(${cb[0]}`, ...cb.slice(1, -1), `${cb[cb.length - 1]});`];
			if (kind === 'state') lines.push(`let x${vars++} = $state(${a.v});`);
			else if (kind === 'prop') props.push(`p${a.k}: x${vars++}`);
			else if (kind === 'now') {
				if (a.ops.some((/** @type {Op} */ o) => o.read)) page.add('read');
				lines.push(...opsCode(a.ops));
			} else if (kind === 'onDestroy') {
				svelte.add('onDestroy');
				page.add('teardown');
				lines.push(`onDestroy(() => teardown(at, ${r}${ownCode(elements(body, true))}));`);
			} else {
				if (a.body.some((/** @type {Op} */ o) => o.read)) page.add('read');
				if (kind === 'onMount') svelte.add('onMount');
				lines.push(...wrap(kind === 'onMount' ? 'onMount' : '$effect', callbackCode(a.body, a.ret, 'at', r, false, page, body)));
			}
		});
		const all = Array.from({ length: vars }, (_, i) => i);
		lines.push(`instances.set(at, { get: [${all.map((i) => `() => x${i}`).join(', ')}], set: [${all.map((i) => `(v) => (x${i} = v)`).join(', ')}] });`);

		/** @param {Node[]} ns @param {string} at @returns {string[]} */
		const nodes = (ns, at) =>
			ns.flatMap((n, j) => {
				const place = `${at}.${j}`;
				const [kind, a] = Object.entries(n)[0];
				if (kind === 'comp') {
					const child = component(a.script, a.body);
					imports.add(child);
					return [`<${child} at="{at}${place}"${a.props.map((/** @type {number} */ v, /** @type {number} */ k) => ` p${k}={${v}}`).join('')} />`];
				}
				if (kind === 'el') {
					const out = [`<i`, `\tid="{at}${place}"`];
					if (a.fade) {
						page.add('slow');
						out.push('\tout:slow');
					}
					a.dirs.forEach((/** @type {Dir} */ d, /** @type {number} */ r) => {
						if (d.body.some((/** @type {Op} */ o) => o.read)) page.add('read');
						const cb = callbackCode(d.body, d.ret, `\`\${at}${place}\``, r, !d.attach, page);
						if (!d.attach) page.add('run');
						cb[0] = (d.attach ? '{@attach ' : 'use:run={') + cb[0];
						cb[cb.length - 1] += '}';
						out.push(...cb.map((l) => `\t${l}`));
					});
					return [...out, '></i>'];
				}
				return [
					`{#if x${a.i}}`,
					...nodes(a.thens, `${place}.0`).map((l) => `\t${l}`),
					...(a.elses.length ? ['{:else}', ...nodes(a.elses, `${place}.1`).map((l) => `\t${l}`)] : []),
					'{/if}'
				];
			});
		const template = ['<b id={at}></b>', ...nodes(body, '')];
		const head = [
			...(svelte.size ? [`import { ${[...svelte].sort().join(', ')} } from 'svelte';`] : []),
			`import { ${[...page].sort().join(', ')} } from './page.js';`,
			...[...imports].sort().map((i) => `import ${i} from './${i}.svelte';`),
			'',
			`let { ${props.join(', ')} } = $props();`
		];
		files.set(`${t.name}/${name}.svelte`, `<svelte:options runes={true} />\n\n<script>\n${[...head, ...lines].map((l) => (l ? `\t${l}` : '')).join('\n')}\n</script>\n\n${template.join('\n')}\n`);
		return name;
	}

	/** @type {string[]} */
	const steps = [];
	/** @type {string[]} */
	const expected = [];
	/** @type {string[]} */
	const calls = [];
	const roots = new Set();
	let mounts = 0;
	const page = new Set();
	const uses = { mount: false, unmount: false };
	let time = 0;
	t.events.forEach((e, i) => {
		const answer = answers[c][i];
		const [kind, a] = typeof e === 'string' ? [e, {}] : Object.entries(e)[0];
		let title = '';
		if (kind === 'flush') {
			title = 'flushSync()';
			calls.push('flushSync();');
		} else if (kind === 'finish') {
			time += 1000;
			title = 'the outros end';
			calls.push(`raf.tick(${time});`);
		} else {
			calls.push(`buttons[${steps.length}].click();`);
			if (kind === 'mount') {
				const name = component(a.script, a.body);
				roots.add(name);
				uses.mount = true;
				title = `mount(${name})`;
				const props = [`at: '${mounts}'`, ...a.props.map((/** @type {number} */ v, /** @type {number} */ k) => `p${k}: ${v}`)];
				steps.push(`() => (trees[${mounts++}] = mount(${name}, { target, props: { ${props.join(', ')} } }))`);
			} else if (kind === 'unmount') {
				uses.unmount = true;
				title = `unmount of tree ${a.k}${a.outro ? ' with its outro' : ''}`;
				steps.push(`() => unmount(trees[${a.k}]${a.outro ? ', { outro: true }' : ''})`);
			} else {
				const at = a.path.join('.');
				page.add('instances');
				title = `a handler of ${at}`;
				const code = a.ops.map((/** @type {Op} */ o) => {
					if (o.read) {
						page.add('read');
						return `read('${at}', ${o.read.i}, x.get[${o.read.i}]());`;
					}
					return o.write ? `x.set[${o.write.i}](${o.write.v});` : `x.set[${o.inc.i}](x.get[${o.inc.i}]() + 1);`;
				});
				steps.push(`() => {\n\t\t\tconst x = instances.get('${at}');\n${code.map((/** @type {string} */ l) => `\t\t\t${l}`).join('\n')}\n\t\t}`);
			}
		}
		const doc = answer.doc.map((p) => p.join('.')).sort();
		expected.push(`\t// ${title}\n\t{\n\t\tlog: [${answer.log.map((l) => `\n\t\t\t${JSON.stringify(line(l))}`).join(',')}${answer.log.length ? '\n\t\t' : ''}],\n\t\tdoc: ${JSON.stringify(doc)}\n\t}`);
	});

	const imports = [
		`import { ${Object.entries(uses).filter(([, v]) => v).map(([k]) => k).join(', ')} } from 'svelte';`,
		...(page.size ? [`import { ${[...page].sort().join(', ')} } from './page.js';`] : []),
		...[...roots].sort().map((r) => `import ${r} from './${r}.svelte';`)
	];
	files.set(`${t.name}/main.svelte`, `<svelte:options runes={true} />\n\n<script>\n${imports.map((l) => `\t${l}`).join('\n')}\n\n\tlet target;\n\tconst trees = [];\n\tconst steps = [\n${steps.map((s) => `\t\t${s}`).join(',\n')}\n\t];\n</script>\n\n{#each steps as step}\n\t<button onclick={step}>step</button>\n{/each}\n<div bind:this={target}></div>\n`);
	files.set(`${t.name}/page.js`, `// ${HEADER}\n${PAGE}`);
	files.set(
		`${t.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';

/** What is logged by each step, and the instances and elements in the document after it, by their places. */
const expected = [
${expected.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model; client mode only: the trees are mounted by calls of mount)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, logs, flushSync${calls.some((l) => l.startsWith('raf')) ? ', raf' : ''} }) {
		const buttons = target.querySelectorAll('button');
		const doc = () => Array.from(target.querySelectorAll('[id]'), (n) => n.id).sort();
		let i = 0;
		const check = () => assert.deepEqual({ step: i, log: logs.splice(0), doc: doc() }, { step: i, ...expected[i++] });
${calls.map((l) => `\t\t${l}\n\t\tcheck();`).join('\n')}
	}
});
`
	);
});

// ---- write or compare ----------------------------------------------------------------------------

/** @param {string} dir @param {string} prefix @returns {string[]} */
function list(dir, prefix = '') {
	if (!fs.existsSync(dir)) return [];
	return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name), `${prefix}${e.name}/`) : [`${prefix}${e.name}`]));
}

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
	console.log(`${NAME}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		const file = path.join(OUT, name);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
	console.log(`${NAME}: wrote ${cases.length} tests`);
}
