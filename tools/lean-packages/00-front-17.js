#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-17) for the runtime errors that the document requires, and for
 * the runtime warnings that it does not require (sec-conformance), from the Lean models (`svelte-model runtime-throws`,
 * formal/lean/SvelteStatic/Pkg00Front17Command.lean).
 *
 * Errors: each group is a component or module that performs many failing operations, catches each error and reads its code from the
 * error alone; the test compares the whole list with the codes of the model, in development and in production mode. The operations
 * of a clause that needs a page of its own (for example a hydration, or a renderer) are not repeated here: the script checks
 * that a test of the suite names the requirement and the code.
 *
 * Warnings: each group performs the operations of some scenarios of `Pkg00Front17Quiet.lean`, most of which must not warn (they
 * throw, have a svelte-ignore comment, or do not meet a condition), next to the operations that must; the expected list is the whole
 * multiset of the codes. The error groups expect no warning at all.
 *
 * The scenario `waterfall-ignored` has no test: the reference never emits `await_waterfall` (Annex F), so a test could not fail.
 *
 * The script stops if the requirements that name a runtime error code in the document are not exactly those of the model
 * (`clauses` and `mentions`), if the steps of algorithms that throw a runtime error are not exactly those of the model (`steps`),
 * or if the model reads another code from an error than the one that the requirement or the step names.
 *
 *   node tools/lean-packages/00-front-17.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { run } from '../lean-check/unified-run.js';

const KEY = '00-front-17';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const SUITE = path.join(ROOT, 'tests/suite');
const OUT = path.join(SUITE, `90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

/** @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir)
		? fs
				.readdirSync(dir, { withFileTypes: true })
				.sort((a, b) => (a.name < b.name ? -1 : 1))
				.flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name)) : [path.join(dir, e.name)]))
		: [];

// ---- the model and the document ------------------------------------------------------------------------
const model = run('runtime-throws', []);
/** @type {Map<string, string>} */
const codeOf = new Map(model.clauses);
if (codeOf.size !== model.clauses.length) throw new Error('a requirement of the model has two codes');
/** The errors of steps that no requirement states: a clause can have two codes. @type {string[][]} */
const stepClauses = model.stepClauses;
for (const e of model.errors) {
	// api.hydrate.svelte-error keeps the error of the component, which the example of the model throws in an effect of its own
	const c = codeOf.get(e.req) ?? (e.req === 'api.hydrate.svelte-error' ? 'effect_orphan' : stepClauses.find(([s, c]) => s === e.req && c === e.dev[0])?.[1]);
	if (!c || [...e.dev, ...e.prod].length !== 6 || [...e.dev, ...e.prod].some((x) => x !== c)) throw new Error(`the model does not read ${c} from the error of ${e.req}`);
}
{
	const errors = new Set();
	let on = false;
	for (const l of fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n')) {
		if (l.startsWith('## ')) on = /\{#sec-diagnostics-catalogue-(client|server|shared)-errors\}/.test(l);
		const m = on && /^\| `([^`]*)` \|/.exec(l);
		if (m) errors.add(m[1]);
	}
	const named = new Map();
	for (const f of list(path.join(ROOT, 'spec')).filter((f) => f.endsWith('.md'))) {
		const text = fs.readFileSync(f, 'utf8');
		for (const m of text.matchAll(/\[\[req:([^\]]+)\]\](.*?)(?=\n\s*\n|\[\[req:|$(?![\s\S]))/gs)) {
			for (const c of m[2].matchAll(/`([a-z_0-9]+)`/g)) if (errors.has(c[1])) named.set(m[1], c[1]);
		}
	}
	// the steps of algorithms that name a runtime error code, by the clause of the algorithm
	const steps = new Set();
	for (const f of list(path.join(ROOT, 'spec')).filter((f) => f.endsWith('.md') && !f.includes('93-annex-d-formal'))) {
		const text = fs.readFileSync(f, 'utf8');
		let section = '';
		for (const m of text.matchAll(/^#+ [^\n]*\{#([\w.-]+)\}|^```algorithm\n([\s\S]*?)\n```/gm)) {
			if (m[1]) section = m[1];
			else for (const c of m[2].matchAll(/[a-z]+(?:_[a-z]+)+/g)) if (errors.has(c[0])) steps.add(`${section} ${c[0]}`);
		}
	}
	const known = new Set(model.steps.map((/** @type {string[]} */ s) => s.join(' ')));
	const differ = [...[...steps].filter((s) => !known.has(s)), ...[...known].filter((s) => !steps.has(s))];
	if (differ.length) throw new Error(`the steps that throw a runtime error differ between the document and the model: ${differ.join(', ')}`);
	const listed = [...model.clauses, ...model.mentions];
	const a = [...named.keys()].filter((r) => !listed.some(([q]) => q === r));
	const b = listed.filter(([q]) => !named.has(q)).map(([q]) => q);
	if (a.length || b.length) throw new Error(`requirements with a runtime error code that the model does not list: ${a.join(', ') || 'none'}; listed without a code in the document: ${b.join(', ') || 'none'}`);
}
/** @type {Map<string, { dev: string[], prod: string[] }>} */
const scenarios = new Map(model.warnings.map((/** @type {any} */ s) => [s.name, s]));

const EMPTY = { 'Empty.svelte': '<p>empty</p>\n' };

// ---- the operations that fail ---------------------------------------------------------------------------
/** The code of an error, read from its message as sec-diagnostic-codes-runtime-errors describes it. */
const CODE = `/** @param {any} e */
export const read = (e) => /^(?:https:\\/\\/svelte\\.dev\\/e\\/)?([a-z_0-9]+)/.exec(e?.message)?.[1] ?? String(e);
/** @param {() => unknown} f */
export function code(f) {
	try {
		f();
	} catch (e) {
		return read(e);
	}
	return 'no error';
}
/** @param {() => unknown} f */
export async function late(f) {
	try {
		await f();
	} catch (e) {
		return read(e);
	}
	return 'no error';
}
`;
/** `run`: an expression that performs the operation and gives the code; `file`: a component that fails while it is mounted or rendered,
 * or that `run` uses as `FAIL`; `as`: the name of the operation, if another one has the same first requirement; `code`: the code of a step
 * that no requirement states.
 * @typedef {{ reqs: string[], run?: string, file?: string, dev?: true, as?: string, code?: string }} Failing */

// in runes mode: a component in legacy mode changes when the page reports state_unsafe_mutation (state.unsafe-mutation.mode)
/** @type {Failing[]} */
const client = [
	{ reqs: ['state.unsafe-mutation.derived', 'derived.unsafe-mutation', 'reactivity.set.unsafe-mutation.derived'], run: 'code(() => derive(() => (n = 1)))' },
	{ reqs: ['state.unsafe-mutation.proxy'], run: 'code(() => derive(() => (p.a = 1)))' },
	{ reqs: ['state.unsafe-mutation.template', 'reactivity.set.unsafe-mutation.block'], file: '<script>\n	let n = $state(0);\n	const bump = () => ++n;\n</script>\n\n{#if bump()}<p>{n}</p>{/if}\n' },
	{ reqs: ['state.proxy.define-fixed'], run: "code(() => Object.defineProperty(p, 'b', { get: () => 1 }))" },
	{ reqs: ['state.proxy.define-fixed'], as: 'define without a value', run: "code(() => Object.defineProperty(p, 'b', { enumerable: true }))" },
	{ reqs: ['derived.unsafe-mutation'], as: 'define in a derived', run: "code(() => derive(() => Object.defineProperty(p, 'a', { value: 1 })))" },
	{ reqs: ['derived.unsafe-mutation'], as: 'delete in a derived', run: 'code(() => derive(() => delete p.a))' },
	{ reqs: ['inspect.unsafe-mutation'], run: 'inspected(() => (n = 1))', dev: true },
	{ reqs: ['state.unsafe-mutation.eager', 'inspect.unsafe-mutation'], as: 'set a property in an inspected expression', run: 'inspected(() => (p.a = 1))', dev: true },
	{ reqs: ['state.unsafe-mutation.eager', 'inspect.unsafe-mutation'], as: 'delete in an inspected expression', run: 'inspected(() => delete p.a)', dev: true },
	{ reqs: ['state.unsafe-mutation.eager'], as: 'untrack in an inspected expression', run: 'inspected(() => untrack(() => (p.a = 1)))', dev: true },
	{ reqs: ['inspect.unsafe-mutation'], as: 'the callback expression', run: 'inspectedWith(() => (n = 1))', dev: true },
	{ reqs: ['state.proxy.prototype-fixed'], run: 'code(() => Object.setPrototypeOf(p, null))' },
	{ reqs: ['derived.self-reference', 'reactivity.derived.self-reference'], run: 'code(() => self)', dev: true },
	{ reqs: ['derived.self-reference', 'reactivity.derived.self-reference'], as: 'self-reference in a later evaluation', run: 'selfAgain()', dev: true },
	{ reqs: [], as: 'self-reference in a teardown', code: 'derived_references_self', run: 'teardown(() => fresh)', dev: true },
	{ reqs: ['effect.orphan'], run: 'code(effect)' },
	{ reqs: ['effect.unowned-derived'], run: 'code(() => derive(effect))' },
	{ reqs: ['effect.in-teardown'], run: 'teardown(effect)' },
	{ reqs: ['effect.update-depth', 'batch.depth-exceeded'], run: 'code(loop)' },
	{ reqs: ['effect.pending.outside'], run: 'code(() => $effect.pending())' },
	{ reqs: ['props.rest.readonly'], file: '<script>\n	let { a, ...rest } = $props();\n	rest.b = 1;\n</script>\n', dev: true },
	{ reqs: ['inspect.orphan'], run: 'code(() => $inspect(n))', dev: true },
	{ reqs: [], as: '$inspect in a derived without an owner', code: 'effect_in_unowned_derived', run: 'code(() => derive(inspect))', dev: true },
	{ reqs: [], as: '$inspect in a teardown', code: 'effect_in_teardown', run: 'teardown(inspect)', dev: true },
	{ reqs: ['store.sub.invalid-shape'], file: '<script>\n	const s = { value: 1 };\n</script>\n\n<p>{$s}</p>\n', dev: true },
	{ reqs: ['each.key.duplicate'], file: '{#each [1, 1] as x (x)}<p>{x}</p>{/each}\n' },
	{ reqs: ['each.key.volatile'], file: '{#each [1, 2] as x ({ x })}<p>{x}</p>{/each}\n', dev: true },
	{ reqs: ['snippet.value.stringify'], file: '{#snippet s()}<b>x</b>{/snippet}\n\n<p>{s}</p>\n', dev: true },
	{ reqs: ['render.nullish'], file: '<script>\n	let s = $state();\n</script>\n\n<p>{@render s()}</p>\n', dev: true },
	{ reqs: ['context.outside'], run: "code(() => getContext('a'))" },
	{ reqs: ['context.create.missing'], file: "<script>\n	import { createContext } from 'svelte';\n\n	const [get] = createContext();\n	get();\n</script>\n" },
	{ reqs: ['lifecycle.outside'], run: 'code(() => onMount(() => {}))' },
	{ reqs: ['lifecycle.legacy-only'], file: "<script>\n	import { \"beforeUpdate\" as before } from 'svelte';\n\n	let { a } = $props();\n	before(() => {});\n</script>\n" },
	{ reqs: ['svelte-element.invalid-this-value'], file: '<script>\n	let tag = $state(1);\n</script>\n\n<svelte:element this={tag} />\n', dev: true },
	{ reqs: ['svelte-boundary.reset-onerror'], file: "<script>\n	function fail() {\n		throw new Error('x');\n	}\n</script>\n\n<svelte:boundary onerror={(e, reset) => reset()}>\n	<p>{fail()}</p>\n	{#snippet failed()}<p>failed</p>{/snippet}\n</svelte:boundary>\n" },
	{ reqs: ['api.misuse.new'], run: "code(() => new Empty({ target: document.createElement('div') }))", dev: true },
	{ reqs: ['api.misuse.legacy-methods'], run: "code(() => mount(Empty, { target: document.createElement('div') }).$set({}))", dev: true },
	{ reqs: ['legacy.dispatcher.outside'], run: 'code(() => createEventDispatcher())' },
	{ reqs: ['legacy.api.create-bubbler'], run: 'code(() => createBubbler())' },
	{ reqs: ['lib.reactivity.unsafe-mutation'], run: 'code(() => derive(() => map.set(1, 2)))' },
	{ reqs: ['lib.reactivity.subscriber.update-unsafe'], run: 'subscriber()' },
	{ reqs: ['async.abort.outside-reaction'], run: 'code(() => getAbortSignal())' },
	{ reqs: ['diag.experimental_async_required.fork'], run: 'code(() => fork(() => {}))' },
	{ reqs: ['diag.experimental_async_required.hydratable'], run: "code(() => hydratable('k', () => 1))" }
];
const CLIENT = `import { mount, flushSync, getContext, onMount, createEventDispatcher, getAbortSignal, fork, hydratable, untrack } from 'svelte';
import { createBubbler } from 'svelte/legacy';
import { SvelteMap, createSubscriber } from 'svelte/reactivity';
import { code } from './code.js';
import Empty from './Empty.svelte';
IMPORTS
let n = $state(0);
const p = $state({ a: 0 });
const map = new SvelteMap();
const self = $derived(reread());
function reread() {
	return self;
}
/** @param {() => unknown} f */
function derive(f) {
	const d = $derived.by(f);
	return d;
}
function effect() {
	$effect(() => {});
}
function inspect() {
	$inspect(n).with(() => {});
}
// the implementation may evaluate the inspected expressions again outside the eager effect (sec-evaluateinspect): only the first evaluation counts
/** @param {() => unknown} f */
function inspected(f) {
	let result;
	$effect.root(() => {
		$inspect((result ??= code(f))).with(() => {});
	})();
	return result;
}
/** @param {() => unknown} f */
function inspectedWith(f) {
	let result;
	$effect.root(() => {
		$inspect(1).with(((result = code(f)), () => {}));
	})();
	return result;
}
// a derived that is not read before the teardown (Annex F: a second read of a derived that reads itself)
const fresh = $derived(rereadFresh());
function rereadFresh() {
	return fresh;
}
let deep = $state(false);
const again = $derived(deep ? rereadAgain() : 0);
function rereadAgain() {
	return again;
}
function selfAgain() {
	if (again !== 0) return 'no first value';
	deep = true;
	return code(() => again);
}
/** @param {() => unknown} f */
function teardown(f) {
	let result;
	const destroy = $effect.root(() => {
		$effect(() => {
			n;
			return () => {
				result ??= code(f);
			};
		});
	});
	flushSync();
	n++;
	flushSync();
	destroy();
	return result;
}
function loop() {
	const destroy = $effect.root(() => {
		$effect(() => {
			n++;
		});
	});
	try {
		flushSync();
	} finally {
		destroy();
	}
}
function subscriber() {
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});
	const destroy = $effect.root(() => {
		$effect(() => subscribe());
	});
	flushSync();
	const result = code(() => derive(() => update()));
	destroy();
	return result;
}
/** @param {any} C */
function mounted(C) {
	return code(() => {
		mount(C, { target: document.createElement('div') });
		flushSync();
	});
}
export function all() {
	const codes = {};
OPS
	return codes;
}
`;

/** @type {Failing[]} */
const clientAsync = [
	{ reqs: ['async.derived.orphan'], run: 'late(async () => {\n		const d = $derived(await Promise.resolve(n));\n		return d;\n	})' },
	{ reqs: ['async.script.function-context-lost'], run: 'late(async () => {\n		await 0;\n		$effect(() => {});\n	})' },
	{ reqs: ['async.fork.commit-discarded'], run: 'late(() => {\n		const f = fork(() => {\n			n = 1;\n		});\n		f.discard();\n		return f.commit();\n	})' },
	{ reqs: ['async.fork.timing'], run: 'inEffect(() => fork(() => {}))' },
	{ reqs: ['state.unsafe-mutation.derived'], as: 'an async derived before its first await', run: 'reported(FAIL)', file: "<script>\n	import { code } from './code.js';\n\n	let { report } = $props();\n	let n = $state(0);\n	async function load() {\n		report(code(() => (n = 1)));\n	}\n	const d = $derived(await load());\n</script>\n\n<p>{d}</p>\n" },
	{ reqs: ['context.set.after-init'], file: "<script>\n	import { setContext } from 'svelte';\n\n	$effect(() => {\n		setContext('a', 1);\n	});\n</script>\n" }
];
const CLIENT_ASYNC = `import { fork, flushSync, mount } from 'svelte';
import { code, late } from './code.js';
IMPORTS
let n = $state(0);
/** @param {() => unknown} f */
function inEffect(f) {
	let result;
	const destroy = $effect.root(() => {
		$effect(() => {
			result = code(f);
		});
	});
	flushSync();
	destroy();
	return result;
}
/** @param {any} C */
function reported(C) {
	let result;
	mount(C, { target: document.createElement('div'), props: { report: (c) => (result ??= c) } });
	return result;
}
/** @param {any} C */
function mounted(C) {
	return code(() => {
		mount(C, { target: document.createElement('div') });
		flushSync();
	});
}
export async function all() {
	const codes = {};
OPS
	return codes;
}
`;

/** @type {Failing[]} */
const server = [
	{ reqs: ['component.mount.server'], run: 'code(() => mount(Empty, {}))' },
	{ reqs: ['async.fork.server'], run: 'code(() => fork(() => {}))' },
	{ reqs: ['api.render.id-prefix-invalid'], run: "code(() => render(Empty, { idPrefix: 'a--b' }).body)" },
	{ reqs: ['api.render.csp-invalid'], run: "code(() => render(Empty, { csp: { hash: true, nonce: 'n' } }))" },
	{ reqs: ['legacy.api.render.options'], run: "code(() => Legacy.render({}, { csp: { hash: true, nonce: 'n' } }))" },
	{ reqs: ['svelte-element.server.invalid-tag'], file: "<script>\n	let tag = 'a b';\n</script>\n\n<svelte:element this={tag} />\n" },
	{ reqs: ['async.ssr.sync-invalid'], file: '<p>{await 1}</p>\n' },
	{ reqs: ['api.render.html-deprecated'], run: 'late(async () => (await render(Empty)).html)' },
	{ reqs: ['api.hydratable.server.context'], run: "code(() => hydratable('k', () => 1))" },
	{ reqs: ['api.hydratable.server.clobbering'], run: 'late(() => render(Clobbering))', dev: true },
	{ reqs: ['api.hydratable.server.rejected'], run: "late(() => render(Value, { props: { value: () => ({ p: Promise.reject(new Error('x')) }) } }))" },
	{ reqs: ['api.hydratable.server.unserializable-promise'], run: 'late(() => render(Value, { props: { value: () => ({ p: Promise.resolve(() => {}) }) } }))' }
];
const SERVER = `import { mount, fork, hydratable } from 'svelte';
import { asClassComponent } from 'svelte/legacy';
import { render } from 'svelte/server';
import { code, late } from './code.js';
import Empty from './Empty.svelte';
import Value from './Value.svelte';
import Clobbering from './Clobbering.svelte';
IMPORTS
const Legacy = asClassComponent(Empty);
/** @param {any} C */
const mounted = (C) => code(() => render(C).body);
export async function all() {
	const codes = {};
OPS
	return codes;
}
`;

/** @typedef {{ name: string, description: string, modes: string[], fails?: Failing[], template?: string, uses?: string[], extra?: string[], files: Record<string, string>, co?: Record<string, any>, isolate?: boolean | string, test?: string, spec?: string[], error?: string }} Group */
/** @type {Group[]} */
const groups = [
	{ name: 'errors-client', description: 'the codes of the runtime errors of operations on the client', modes: ['client'], fails: client, template: CLIENT, files: EMPTY, isolate: true, co: { runes: true } },
	{ name: 'errors-client-async', description: 'the codes of the runtime errors of operations on the client in async mode', modes: ['client'], fails: clientAsync, template: CLIENT_ASYNC, files: {}, isolate: true, co: { experimental: { async: true } } },
	{
		name: 'errors-server',
		description: 'the codes of the runtime errors of operations on the server (server only: they are operations of server code)',
		modes: ['server'],
		fails: server,
		template: SERVER,
		isolate: 'an asynchronous render that starts right after a failed synchronous one leaves a render context set for the tests after this one (Annex F, sec-annex-f-ssr-context-leak)',
		co: { experimental: { async: true } },
		files: {
			...EMPTY,
			'Value.svelte': "<script>\n	import { hydratable } from 'svelte';\n\n	let { value } = $props();\n	hydratable('k', value);\n</script>\n",
			'Clobbering.svelte': "<script>\n	import { hydratable } from 'svelte';\n\n	hydratable('k', () => 1);\n	hydratable('k', () => 2);\n</script>\n"
		}
	},
	// ---- warnings
	{
		name: 'warnings-state',
		description: 'searches in a state array that warn, find the item or throw; assignments whose value is used, not used, the same proxy, or that throw; $state.snapshot, a bind: directive and a bound prop with and without svelte-ignore comments; mutations of a prop with a comment, of a rest property, and one that throws',
		uses: ['search', 'search-found', 'search-throws', 'assign', 'assign-statement', 'assign-proxy', 'assign-throws', 'snapshot', 'snapshot-ignored', 'mutation-ignored', 'mutation-rest', 'mutation-throws', 'binding', 'binding-ignored', 'check', 'check-ignored'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	import Child from './Child.svelte';

	const o = { a: 1 };
	const p = $state(o);
	const list = $state([o]);
	const q = $state({ a: null });
	const plain = { a: 'x' };
	const other = { a: 'y' };
	let nothing;
	const throws = (f) => {
		try {
			f();
		} catch {
			return true;
		}
		return false;
	};

	export function all() {
		const results = [list.includes(o), list.includes(list[0]), throws(() => Array.prototype.includes.call(undefined, o))];
		const used = (q.a = {});
		q.a = {};
		const same = (q.a = q.a);
		results.push(throws(() => String((nothing.a = {}))));
		$state.snapshot(() => {});
		// svelte-ignore state_snapshot_uncloneable
		$state.snapshot(() => {});
		return [...results, typeof used, same === q.a];
	}
</script>

<input bind:value={plain.a} />
<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={other.a} />
<Child value={p} rested={p} missing={undefined} {throws} />
`,
			'Child.svelte': `<script>
	import Grandchild from './Grandchild.svelte';

	let { value = $bindable(), missing, throws, ...rest } = $props();

	function change() {
		// svelte-ignore ownership_invalid_mutation
		value.a = 5;
		rest.rested.a = 6;
		throws(() => {
			missing.a = 7;
		});
	}
</script>

<button onclick={change}>{value.a}</button>
<Grandchild bind:value />
<!-- svelte-ignore ownership_invalid_binding -->
<Grandchild bind:value />
`,
			'Grandchild.svelte': `<script>
	let { value = $bindable() } = $props();
</script>

<p>{value.a}</p>
`
		},
		test: `	test({ target, instance, assert, flushSync }) {
		assert.deepEqual(instance.all(), [false, true, true, true, 'object', true]);
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('button').textContent, '6');
	}`
	},
	{
		name: 'warnings-events-derived',
		description: 'event attributes whose value is not a function, is a function, or is undefined; reads of a derived whose owner is live after a write and after an aborting disconnection, the first read of a derived whose owner was destroyed, and a read of such a derived when a dependency throws',
		uses: ['handler', 'handler-function', 'handler-undefined', 'derived-live', 'derived-aborted', 'derived-first', 'derived-throws'],
		modes: ['client'],
		isolate: true,
		files: {
			'main.svelte': `<script>
	import { getAbortSignal, flushSync } from 'svelte';

	let log = $state('');
	let bad = $state('');
	let none = $state();
	let n = $state(1);

	export function all() {
		let live, aborted, first, throws, signal;
		const keep = $effect.root(() => {
			const a = $derived(n * 2);
			const b = $derived.by(() => {
				signal = getAbortSignal();
				return n * 3;
			});
			const inner = $derived.by(() => {
				if (n > 1) throw new Error('inner');
				return n;
			});
			$effect.root(() => {
				const outer = $derived(inner);
				throws = () => outer;
				throws();
			})();
			live = () => a;
			aborted = () => b;
			live();
		});
		$effect.root(() => {
			const c = $derived(n * 4);
			first = () => c;
		})();
		const reader = $effect.root(() => {
			$effect(() => {
				aborted();
			});
		});
		flushSync();
		reader();
		const before = [signal.aborted, aborted(), first()];
		n = 2;
		const after = [live()];
		try {
			throws();
		} catch (e) {
			after.push(e instanceof Error);
		}
		keep();
		return [...before, ...after];
	}
</script>

<button onclick={(bad = undefined)}>{bad}</button>
<button onclick={() => (log += 'x')}>{log}</button>
<button onclick={none}>none</button>
`
		},
		test: `	test({ target, instance, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) button.click();
		flushSync();
		assert.equal(target.querySelectorAll('button')[1].textContent, 'x');
		assert.deepEqual(instance.all(), [true, 3, 4, 4, true]);
	}`
	},
	{
		name: 'warnings-debug-inspect',
		description: '{@debug} with two functions, and with a derived that throws between them; $inspect of a function; a teardown function that reads a derived whose owner was destroyed',
		uses: ['debug', 'debug-throws', 'inspect', 'derived-teardown'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	import { mount, flushSync } from 'svelte';
	import Debug from './Debug.svelte';

	const o = $state({ a: 1 });
	let n = $state(1);
	let inspections = 0;

	export function all() {
		const results = [];
		for (const fails of [false, true]) {
			try {
				mount(Debug, { target: document.createElement('div'), props: { fails } });
				results.push('mounted');
			} catch (e) {
				results.push(e.message.split('\\n')[0]);
			}
		}
		$effect.root(() => {
			$inspect(o, () => {}).with(() => inspections++);
		})();
		let read, value;
		$effect.root(() => {
			const d = $derived(n * 2);
			read = () => d;
			read();
		})();
		const root = $effect.root(() => {
			$effect(() => () => (value = read()));
		});
		flushSync();
		n = 2;
		root();
		return [...results, value];
	}
	export const count = () => inspections;
</script>
`,
			'Debug.svelte': `<script>
	let { fails } = $props();
	const f = () => {};
	const x = $derived.by(() => {
		if (fails) throw new Error('x');
		return 1;
	});
	const g = () => {};
</script>

{@debug f, x, g}
`
		},
		test: `	test({ instance, assert }) {
		assert.deepEqual(instance.all(), ['mounted', 'x', 4]);
		assert.equal(instance.count(), DEV);
	}`
	},
	{
		name: 'warnings-head-missing',
		description: 'hydration when the head content of the server render is not in document.head (hydrate only: hydrates a second time)',
		uses: ['head-missing'],
		modes: ['hydrate'],
		files: {
			'main.svelte': `<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:head>
	<meta name="front-17-missing" content="0" />
</svelte:head>
<p>text</p>
`
		},
		test: `	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const metas = () => document.head.querySelectorAll('meta[name="front-17-missing"]').length;
		assert.equal(metas(), 1);
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.equal(metas(), 2);
		assert.equal(d.querySelector('p'), p);
		await unmount(exports);
		d.remove();
	}`
	},
	{
		name: 'warnings-render-failed',
		description: 'a render that fails while a hydratable promise has not settled (server only: the warning belongs to server rendering)',
		uses: ['render-failed'],
		modes: ['server'],
		co: { experimental: { async: true } },
		files: {
			'main.svelte.js': `import { render } from 'svelte/server';
import App from './App.svelte';

export async function all() {
	try {
		await render(App);
	} catch (e) {
		return e.message;
	}
}
`,
			'App.svelte': `<script>
	import { hydratable } from 'svelte';

	hydratable('late', () => new Promise((f) => setTimeout(() => f(1), 10)));
	throw new Error('user');
</script>
`
		},
		test: `	async testServer({ module, assert }) {
		assert.equal(await module.all(), 'user');
	}`
	}
];
/** An img and an {@html} tag, hydrated with other props than those of the server render. */
for (const [name, comment, value, uses, description] of [
	['same-url', '', '/a.png', 'hydration-same-url', 'the src of an img is another spelling of the URL that the server rendered, and an {@html} tag has another value'],
	['src-ignored', '<!-- svelte-ignore hydration_attribute_changed -->\n', 'b.png', 'hydration-src-ignored', 'an img with another src and an {@html} tag with another value, after comments that ignore the code of the first'],
	['html-ignored', '<!-- svelte-ignore hydration_html_changed -->\n', 'b.png', 'hydration-html-ignored', 'an img with another src and an {@html} tag with another value, after comments that ignore the code of the second'],
	['plain', '', 'b.png', 'hydration', 'an img with another src and an {@html} tag with another value']
]) {
	groups.push({
		name: `warnings-hydration-${name}`,
		description: `${description} (hydrate only: hydrates with other props than the server render)`,
		uses: [uses],
		modes: ['hydrate'],
		files: {
			'main.svelte': `<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { value = 'a.png' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

${comment}<img alt="" src={value} />
<div>
	${comment.trimEnd()}{@html value}
</div>
`
		},
		test: `	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d, props: { value: ${JSON.stringify(value)} } });
		flushSync();
		assert.equal(d.querySelector('img').getAttribute('src'), 'a.png');
		await unmount(exports);
		d.remove();
	}`
	});
}

// ---- the files ------------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const used = new Set(['waterfall-ignored']);
/** @type {Set<string>} */
const tested = new Set();
let tests = 0;
for (const g of groups) {
	for (const mode of /** @type {const} */ (['dev', 'prod'])) {
		const fails = (g.fails ?? []).filter((f) => mode === 'dev' || !f.dev);
		const expected = (g.uses ?? []).flatMap((name) => {
			const s = scenarios.get(name);
			if (!s) throw new Error(`no scenario ${name}`);
			used.add(name);
			return s[mode];
		});
		const own = { ...g.files };
		const reqs = [...new Set(fails.flatMap((f) => f.reqs))];
		// $inspect does nothing in production mode
		let test = g.test?.replace('DEV', mode === 'dev' ? '1' : '0');
		if (g.template) {
			/** @type {Record<string, string>} */
			const codes = {};
			const imports = [];
			const ops = [];
			fails.forEach((f, i) => {
				const [c, ...rest] = f.code ? [f.code] : f.reqs.map((r) => codeOf.get(r));
				if (f.code && !stepClauses.some(([, x]) => x === f.code)) throw new Error(`no step with the code ${f.code}`);
				const name = f.as ?? f.reqs[0];
				if (name in codes) throw new Error(`two operations with the name ${name}`);
				if (!c || rest.some((x) => x !== c)) throw new Error(`no single code for ${f.reqs.join(', ')}`);
				for (const r of f.reqs) tested.add(r);
				codes[name] = c;
				if (f.file) {
					own[`Fail${i}.svelte`] = f.file;
					imports.push(`import Fail${i} from './Fail${i}.svelte';`);
				}
				const e = f.run ? f.run.replace('FAIL', `Fail${i}`) : `mounted(Fail${i})`;
				ops.push(`	codes['${name}'] = ${/** @type {string} */ (e).startsWith('late(') ? 'await ' : ''}${e};`);
			});
			own['code.js'] = CODE;
			own['main.svelte.js'] = g.template.replace('IMPORTS', () => imports.join('\n') + (imports.length ? '\n' : '')).replace('OPS', () => ops.join('\n'));
			const expectedText = JSON.stringify(codes, null, '\t').replace(/\n/g, '\n\t\t');
			test = `	async ${g.modes[0] === 'server' ? 'testServer' : 'test'}({ module, assert }) {
		assert.deepEqual(await module.all(), ${expectedText});
	}`;
		}
		const spec = [
			...(reqs.length ? ['conformance.runtime.error', 'conformance.runtime.error-code', ...reqs] : []),
			'conformance.runtime.no-other-warnings'
		];
		const dir = `${g.name}-${mode}`;
		tests++;
		for (const [f, text] of Object.entries(own)) files.set(`${dir}/${f}`, text);
		files.set(
			`${dir}/test.js`,
			`// Generated by tools/lean-packages/00-front-17.js from the Lean models of the runtime errors and warnings
// (formal/lean/SvelteStatic/Pkg00Front17Command.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${mode === 'dev' ? 'Development' : 'Production'} mode: ${g.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(g.modes)},
	level: 'reference',
	compileOptions: ${JSON.stringify({ dev: mode === 'dev', ...g.co })},
${g.isolate ? `\tisolate: true,${typeof g.isolate === 'string' ? ` // ${g.isolate}` : ''}\n` : ''}	runtimeWarnings: ${JSON.stringify(Object.fromEntries(g.modes.map((m) => [m, expected])))},
${test}
});
`
		);
	}
}
const unused = [...scenarios.keys()].filter((n) => !used.has(n));
if (unused.length) throw new Error(`no test for the scenarios ${unused.join(', ')}`);

// the requirements without an operation here: a test of the suite names the requirement and the code
{
	const texts = list(SUITE)
		.filter((f) => path.basename(f) === 'test.js' && !f.startsWith(OUT + path.sep))
		.map((f) => fs.readFileSync(f, 'utf8'));
	const missing = [...codeOf].filter(([r, c]) => !tested.has(r) && !texts.some((t) => (t.includes(`'${r}'`) || t.includes(`"${r}"`)) && t.includes(c)));
	if (missing.length) throw new Error(`no test for the runtime errors of ${missing.map(([r]) => r).join(', ')}`);
}

const extra = list(OUT)
	.map((f) => path.relative(OUT, f).split(path.sep).join('/'))
	.filter((f) => !files.has(f));
if (check) {
	const bad = extra.map((f) => `${f}: extra`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`${f}: missing`);
		else if (fs.readFileSync(p, 'utf8') !== text) bad.push(`${f}: different`);
	}
	if (bad.length) {
		console.error(bad.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of extra) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`90-formal-pkg-${KEY}: ${tests} tests, ${tested.size} of ${codeOf.size} requirements with a runtime error`);
