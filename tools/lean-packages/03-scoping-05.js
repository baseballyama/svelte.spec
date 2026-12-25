#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-05) for store subscriptions on the client
 * (sec-store-subscriptions-client) from the Lean model of SvelteStdlib/Pkg03Scoping05*.lean: the command
 * `svelte-model store-subscriptions`, which runs `runOps`, the function that the theorems are about.
 *
 * A case is a component and the program of the model that it stands for. The first list of operations is the
 * creation of the component, and each following one the click of a button, with a flush. After each
 * the test compares, in order, the calls of `subscribe`, of unsubscribers (and whether they got the object
 * that `subscribe` returned as `this`) and of `set`, and the values and errors that the component logs.
 *
 * The model runs the algorithm with the corrections that the requirements need (`Cfg.fixed`). Where svelte 5.59.2
 * gives another result (a replaced store that calls its subscriber, a new store that has not called it, `null` as
 * the store after the destruction), no test is generated: the generator fails if a program depends
 * on the corrections. (Another case without a test: a store name that gets its previous store back before the next
 * evaluation, after which svelte 5.59.2 keeps the ended subscription.)
 *
 *   node tools/lean-packages/03-scoping-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-03-scoping-05';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/**
 * The program is described in SvelteStdlib/Pkg03Scoping05Command.lean.
 * @typedef {{ name: string, spec: string[], description: string, level?: string, program: any, files: Record<string, string> }} Case
 */

const undef = { undef: true };
const nan = { nan: true };
const obj = (/** @type {number} */ n) => ({ obj: n });
const sig = (/** @type {number} */ n) => ({ sig: n });
const code = (/** @type {any[]} */ ...ins) => ({ code: ins });
/** Log the store subscription `n` of instance `i`, whose store name has the value `ref`. */
const log = (/** @type {number} */ i, /** @type {number} */ n, /** @type {any} */ ref) => ({ log: [i, n, ref] });
const set = (/** @type {number} */ s, /** @type {any} */ v) => ({ set: [s, v] });
/** A click of a button. */
const click = (/** @type {any[]} */ ...ins) => [code(...ins), 'flush'];

const STORES = `import { writable } from 'svelte/store';

/** The objects that are used as values; their names are their numbers in the model. */
export const objects = Array.from({ length: 20 }, (_, n) => ({ n }));

const show = (v) => (Object.is(v, -0) ? '-0' : typeof v === 'object' && v !== null ? \`object \${v.n}\` : String(v));

/** Log a value, or the error that its evaluation throws. */
export function say(get) {
	let text;
	try {
		text = show(get());
	} catch (e) {
		text = e instanceof TypeError ? 'TypeError' : /\\b[a-z]+(_[a-z]+)+\\b/.exec(e.message)[0];
	}
	console.log(text);
	return '';
}

/** A store that passes every value that it is set to, with a log of the calls of its methods. */
export function custom(id, { init, first, reads, returns = 'function' }) {
	let value = init;
	const subscribers = new Set();
	return {
		subscribe(run) {
			console.log(\`subscribe \${id}\`);
			reads?.();
			subscribers.add(run);
			for (const v of first ?? [value]) run(v);
			let result;
			function stop() {
				console.log(\`unsubscribe \${id}\${this === result ? ' with this' : ''}\`);
				subscribers.delete(run);
			}
			if (returns === 'function') result = stop;
			if (returns === 'object') result = { unsubscribe: stop };
			if (returns === 'null') result = null;
			if (returns === 'both') result = Object.assign(() => console.log('wrong function'), { unsubscribe: stop });
			return result;
		},
		set(v) {
			console.log(\`set \${id} \${show(v)}\`);
			value = v;
			for (const run of [...subscribers]) run(v);
		}
	};
}

/** \`writable\` of svelte/store with the same log. */
export function logged(id, init) {
	const store = writable(init);
	return {
		subscribe(run) {
			console.log(\`subscribe \${id}\`);
			const stop = store.subscribe(run);
			return () => {
				console.log(\`unsubscribe \${id}\`);
				stop();
			};
		},
		set(v) {
			console.log(\`set \${id} \${show(v)}\`);
			store.set(v);
		}
	};
}
`;

/** The component \`main.svelte\`: a script and a template; every button is one click of the test. */
const component = (/** @type {string} */ script, /** @type {string[]} */ clicks, /** @type {string} */ template) =>
	`<script>
	import { say, custom, logged, objects } from './stores.js';
${script
	.trim()
	.split('\n')
	.map((l) => (l ? `\t${l}` : l))
	.join('\n')}
</script>

${clicks.map((c) => `<button onclick={() => { ${c} }}></button>\n`).join('')}
${template}
`;

/** An if block over the signal 0 that contains the effects `es` of instance `i`. */
const block = (/** @type {number[]} */ es, /** @type {number | undefined} */ i) => ({
	code: [{ ret: 0 }],
	life: { true: es.map((e) => ({ mount: e })), false: [...es.map((e) => ({ stop: e })), ...(i === undefined ? [] : [{ close: i }])] }
});

/** @type {Case[]} */
const cases = [];

cases.push({
	name: 'contract',
	spec: ['store.sub.contract-function', 'store.sub.contract-object', 'store.sub.unsubscribe-destroy'],
	description: 'When the instance is destroyed, the function that subscribe returned is called, or the method unsubscribe with the object (or function) as this, once for each subscription',
	program: {
		signals: [true],
		stores: [{ init: 1 }, { init: 2, ret: 'object' }, { init: 3, ret: 'both' }],
		effects: [block([1], 0), { code: [log(0, 0, obj(0)), log(0, 1, obj(1)), log(0, 2, obj(2))] }],
		ops: [[{ mount: 0 }, 'flush'], click({ put: [0, false] })]
	},
	files: {
		'main.svelte': component(
			`import Child from './Child.svelte';
let shown = $state(true);
const stores = [custom(0, { init: 1 }), custom(1, { init: 2, returns: 'object' }), custom(2, { init: 3, returns: 'both' })];`,
			['shown = false'],
			'{#if shown}<Child {stores} />{/if}'
		),
		'Child.svelte': `<script>
	import { say } from './stores.js';
	let { stores } = $props();
	const [a, b, c] = stores;
</script>

{say(() => $a)}{say(() => $b)}{say(() => $c)}
`
	}
});

cases.push({
	name: 'shape',
	spec: ['store.sub.contract-nullish', 'store.sub.invalid-shape', 'store.sub.nullish'],
	description: 'An evaluation throws a TypeError if subscribe returns undefined or null, and store_invalid_shape for a value without a callable subscribe; it is undefined for undefined and null',
	level: 'diagnostic',
	program: {
		stores: [{ init: 1, ret: 'nullish' }, null, { init: 1, ret: 'nullish' }],
		ops: [[code(log(0, 0, obj(0)), log(0, 1, obj(1)), log(0, 2, 5), log(0, 3, 'text'), log(0, 4, null), log(0, 5, undef), log(0, 6, false), log(0, 7, obj(2)))]]
	},
	files: {
		'main.svelte': component(
			`const a = custom(0, { init: 1, returns: 'nullish' });
const b = { subscribe: 1 };
const c = 5;
const d = 'text';
const e = null;
const f = undefined;
const g = false;
const h = custom(2, { init: 1, returns: 'null' });
say(() => $a);
say(() => $b);
say(() => $c);
say(() => $d);
say(() => $e);
say(() => $f);
say(() => $g);
say(() => $h);`,
			[],
			''
		)
	}
});

cases.push({
	name: 'initial-values',
	spec: ['store.sub.initial-sync-values', 'store.sub.value', 'store.sub.update'],
	description: 'A derived that subscribes to a store which passes three values during subscribe gets the last one, without an error; later values update it',
	program: {
		stores: [{ init: 0, first: [1, 2, 3] }],
		deriveds: [[{ get: [0, 0, obj(0)] }]],
		effects: [{ code: [{ der: 0 }] }],
		ops: [[{ mount: 0 }, 'flush'], click(set(0, 4)), click(set(0, 4)), click(set(0, 5), { der: 0 }, set(0, 6))]
	},
	files: {
		'main.svelte': component(
			`const s = custom(0, { first: [1, 2, 3] });
const d = $derived($s);`,
			['s.set(4)', 's.set(4)', 's.set(5); say(() => d); s.set(6)'],
			'{say(() => d)}'
		)
	}
});

const EQ = [1, 1, 'a', 'a', nan, nan, obj(7), obj(7), null, null, undef, undef, true, true];
const js = (/** @type {any} */ v) => (v?.undef ? 'undefined' : v?.nan ? 'NaN' : v?.obj !== undefined ? `objects[${v.obj}]` : JSON.stringify(v));
cases.push({
	name: 'equality',
	spec: ['store.sub.equality', 'store.sub.update'],
	description: 'A template expression runs again when the store passes the same object again, and not for the same primitive value or NaN after NaN',
	program: {
		stores: [{ init: 0 }],
		effects: [{ code: [log(0, 0, obj(0))] }],
		ops: [[{ mount: 0 }, 'flush'], ...EQ.map((v) => click(set(0, v)))]
	},
	files: { 'main.svelte': component(`const s = custom(0, { init: 0 });`, EQ.map((v) => `s.set(${js(v)})`), '{say(() => $s)}') }
});

cases.push({
	name: 'first-value-later',
	spec: ['store.sub.async-first-value', 'store.sub.update'],
	description: 'The value is undefined until the store calls the subscriber for the first time, and this call updates the readers',
	program: {
		stores: [{ init: 1, first: [] }],
		effects: [{ code: [log(0, 0, obj(0))] }],
		ops: [[code(log(0, 0, obj(0))), { mount: 0 }, 'flush'], click(log(0, 0, obj(0))), click(set(0, 2)), click(log(0, 0, obj(0)))]
	},
	files: {
		'main.svelte': component(
			`const s = custom(0, { first: [] });
say(() => $s);`,
			['say(() => $s)', 's.set(2)', 'say(() => $s)'],
			'{say(() => $s)}'
		)
	}
});

cases.push({
	name: 'subscribe-untracked',
	spec: ['store.sub.subscribe-untracked'],
	description: 'An effect and a derived whose evaluation first subscribes do not depend on the state that subscribe reads; they do depend on the store',
	program: {
		signals: [0],
		stores: [{ init: 1, reads: [0] }, { init: 2, reads: [0] }],
		deriveds: [[{ say: 'derived' }, { get: [0, 1, obj(1)] }]],
		effects: [{ code: [log(0, 0, obj(0))] }, { code: [{ der: 0 }] }],
		ops: [[{ mount: 0 }, { mount: 1 }, 'flush'], click({ put: [0, 1] }), click(set(0, 3)), click(set(1, 4)), click({ put: [0, 2] })]
	},
	files: {
		'main.svelte': component(
			`let x = $state(0);
const a = custom(0, { init: 1, reads: () => x });
const b = custom(1, { init: 2, reads: () => x });
const d = $derived((say(() => 'derived'), $b));
$effect(() => {
	say(() => $a);
});
$effect(() => {
	say(() => d);
});`,
			['x = 1', 'a.set(3)', 'b.set(4)', 'x = 2'],
			''
		)
	}
});

cases.push({
	name: 'one-subscription',
	spec: ['store.sub.subscribe-once'],
	description: 'References in the script, a derived, two effects and an event handler share one subscription',
	program: {
		stores: [{ init: 1, writable: true }],
		deriveds: [[{ get: [0, 0, obj(0)] }]],
		effects: [{ code: [log(0, 0, obj(0)), { der: 0 }] }, { code: [log(0, 0, obj(0))] }],
		ops: [[code(log(0, 0, obj(0))), { mount: 0 }, { mount: 1 }, 'flush'], click(log(0, 0, obj(0))), click(set(0, 2))]
	},
	files: {
		'main.svelte': component(
			`const s = logged(0, 1);
const d = $derived($s);
say(() => $s);
$effect(() => {
	say(() => $s);
	say(() => d);
});
$effect(() => {
	say(() => $s);
});`,
			['say(() => $s)', 's.set(2)'],
			''
		)
	}
});

cases.push({
	name: 'lazy-and-lifetime',
	spec: ['store.sub.lazy', 'store.sub.lifetime'],
	description: 'A subscription in a branch is made when the branch is first rendered; it stays when the branch is destroyed, and the new branch reads its current value without a new subscription',
	program: {
		signals: [false],
		stores: [{ init: 1 }],
		effects: [block([1], undefined), { code: [log(0, 0, obj(0))] }],
		ops: [
			[{ mount: 0 }, 'flush'],
			click(set(0, 2)),
			click({ put: [0, true] }),
			click({ put: [0, false] }),
			click(set(0, 3)),
			click({ put: [0, true] }),
			click(set(0, 4))
		]
	},
	files: {
		'main.svelte': component(
			`let shown = $state(false);
const s = custom(0, { init: 1 });`,
			['s.set(2)', 'shown = true', 'shown = false', 's.set(3)', 'shown = true', 's.set(4)'],
			'{#if shown}{say(() => $s)}{/if}'
		)
	}
});

cases.push({
	name: 'read-after-set',
	spec: ['store.sub.script-read', 'store.sub.value'],
	description: 'After store.set(v) and $store = v the next read gives v, without a flush, in the script and in an event handler',
	program: {
		stores: [{ init: 1, writable: true }, { init: 5, ret: 'object' }],
		ops: [
			[code(set(0, 2), log(0, 0, obj(0)), set(0, 3), log(0, 0, obj(0)), log(0, 1, obj(1)), set(1, 6), log(0, 1, obj(1)))],
			click(set(0, 4), log(0, 0, obj(0)), set(0, 5), log(0, 0, obj(0)), set(1, 7), log(0, 1, obj(1)))
		]
	},
	files: {
		'main.svelte': component(
			`const a = logged(0, 1);
const b = custom(1, { init: 5, returns: 'object' });
a.set(2);
say(() => $a);
$a = 3;
say(() => $a);
say(() => $b);
$b = 6;
say(() => $b);`,
			['a.set(4); say(() => $a); $a = 5; say(() => $a); $b = 7; say(() => $b)'],
			''
		)
	}
});

const assign = (/** @type {any} */ v) => ({ assign: [0, 0, 0, v] });
cases.push({
	name: 'store-change',
	spec: ['store.sub.store-change', 'store.sub.nullish', 'store.sub.update'],
	description: 'When the store name gets another store, the previous one is unsubscribed and the new one subscribed; null and undefined give undefined, and the previous store has no effect any more',
	program: {
		signals: [obj(0)],
		stores: [{ init: 1 }, { init: 2, ret: 'object' }],
		effects: [{ code: [log(0, 0, sig(0))] }],
		ops: [
			[{ mount: 0 }, 'flush'],
			click(assign(obj(1))),
			click(set(0, 3)),
			click(set(1, 4)),
			click(assign(null), log(0, 0, sig(0))),
			click(assign(undef)),
			click(assign(obj(0)), log(0, 0, sig(0)))
		]
	},
	files: {
		'main.svelte': component(
			`const a = custom(0, { init: 1 });
const b = custom(1, { init: 2, returns: 'object' });
let s = $state.raw(a);`,
			['s = b', 'a.set(3)', 'b.set(4)', 's = null; say(() => $s)', 's = undefined', 's = a; say(() => $s)'],
			'{say(() => $s)}'
		)
	}
});

const CHILD = `<script>
	import { say } from './stores.js';
	let { stores, api } = $props();
	const [a, b] = stores;
	api.read = () => {
		say(() => $a);
		say(() => $b);
	};
	api.write = (v) => {
		$a = v;
	};
	$effect(() => () => {
		say(() => $a);
		$a = 5;
		say(() => $a);
	});
</script>

{say(() => $a)}
`;
cases.push({
	name: 'destroyed',
	spec: ['store.sub.destroyed', 'store.sub.unsubscribe-destroy'],
	description: 'In a teardown function and after the destruction of the instance, a read gives the current value of the store and an assignment calls set; after the destruction each read subscribes and unsubscribes',
	program: {
		signals: [true],
		stores: [{ init: 1, writable: true }, { init: 2, first: [8, 9], ret: 'object' }],
		effects: [
			block([1, 2], 0),
			{ code: [log(0, 0, obj(0))] },
			{ code: [], tear: [log(0, 0, obj(0)), set(0, 5), log(0, 0, obj(0))] }
		],
		ops: [
			[{ mount: 0 }, 'flush'],
			click({ put: [0, false] }),
			click(log(0, 0, obj(0)), log(0, 1, obj(1))),
			click(set(0, 6), log(0, 0, obj(0)), log(0, 1, obj(1))),
			click(set(0, 7))
		]
	},
	files: {
		'main.svelte': component(
			`import Child from './Child.svelte';
let shown = $state(true);
const stores = [logged(0, 1), custom(1, { first: [8, 9], returns: 'object' })];
const api = {};`,
			['shown = false', 'api.read()', 'api.write(6); api.read()', 'api.write(7)'],
			'{#if shown}<Child {stores} {api} />{/if}'
		),
		'Child.svelte': CHILD
	}
});

cases.push({
	name: 'instances',
	spec: ['store.sub.per-instance', 'store.sub.unsubscribe-destroy'],
	description: 'Two instances subscribe to the same store separately; the destruction of one ends only its subscription',
	program: {
		signals: [true],
		stores: [{ init: 1, writable: true }],
		effects: [block([1], 0), { code: [log(0, 0, obj(0))] }, { code: [log(1, 0, obj(0))] }],
		ops: [[{ mount: 0 }, { mount: 2 }, 'flush'], click(set(0, 2)), click({ put: [0, false] }), click(set(0, 3))]
	},
	files: {
		'main.svelte': component(
			`import Child from './Child.svelte';
let shown = $state(true);
const store = logged(0, 1);`,
			['store.set(2)', 'shown = false', 'store.set(3)'],
			'{#if shown}<Child {store} />{/if}\n<Child {store} />'
		),
		'Child.svelte': `<script>
	import { say } from './stores.js';
	let { store } = $props();
	const s = store;
</script>

{say(() => $s)}
`
	}
});

// ---- expected values ------------------------------------------------------------------------------

function model(/** @type {any} */ program) {
	const out = JSON.parse(execFileSync(BIN, ['store-subscriptions'], { input: JSON.stringify(program), encoding: 'utf8' }));
	if (out.error) throw new Error(out.error);
	return out;
}

const show = (/** @type {any} */ v) => (v?.undef ? 'undefined' : v?.nan ? 'NaN' : v?.negz ? '-0' : v?.obj !== undefined ? `object ${v.obj}` : String(v));

/** For each list of operations, the lines that the component and the stores log. */
function observe(/** @type {Case} */ c) {
	const out = model(c.program);
	if (!isDeepStrictEqual(out, model({ ...c.program, fixed: false }))) throw new Error(`${c.name} depends on the corrections of the algorithm`);
	return out.map((/** @type {any[][]} */ events) =>
		events.map(([kind, ...x]) => {
			if (kind === 'subscribe') return `subscribe ${x[0]}`;
			if (kind === 'unsubscribe') return `unsubscribe ${x[0]}${x[1] ? ' with this' : ''}`;
			if (kind === 'set') return `set ${x[0]} ${show(x[1])}`;
			if (kind === 'log') return show(x[0]);
			throw new Error(`${c.name}: an exception that nothing catches`);
		})
	);
}

function testFile(/** @type {Case} */ c) {
	return `// Generated by tools/lean-packages/03-scoping-05.js from the Lean model of store subscriptions
// (formal/lean/SvelteStdlib/Pkg03Scoping05.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

/** What is logged when the component is created, and at the click of each button. */
const expected = [
${observe(c)
	.map((/** @type {string[]} */ e) => `	${JSON.stringify(e)}`)
	.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model of store subscriptions on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true, dev: true },${c.level ? `\n	level: ${JSON.stringify(c.level)},` : ''}

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs.splice(0), expected[0], 'creation');
		target.querySelectorAll('button').forEach((button, i) => {
			button.click();
			flushSync();
			assert.deepEqual(logs.splice(0), expected[i + 1], \`click \${i + 1}\`);
		});
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c));
	files.set(`${c.name}/stores.js`, STORES);
	for (const [f, text] of Object.entries(c.files)) files.set(`${c.name}/${f}`, text);
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra file ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing file ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different file ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: wrote ${cases.length} tests`);
}
