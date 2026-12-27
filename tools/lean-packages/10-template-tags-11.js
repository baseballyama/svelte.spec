#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-11) for the evaluation of const tags at
 * run time from the Lean model `svelte-model const-tags` (formal/lean/SvelteRender/Pkg10TemplateTags11*.lean),
 * whose definitions the theorems of the package are about: the values of the bindings, their updates, the runs of
 * the initializers, the order in legacy mode, reads of later const tags, and const tags that a snippet of a
 * component element or of a boundary reads.
 *
 * Every expected value is one of the model. `log('l', e)` logs the label `l` when `e` has been evaluated. The server
 * runs the initializers in the order of the model. On the client a const tag may run earlier than at its first read
 * (const.lazy), so there the labels of a step are compared without their order, and every labelled tag is read. An
 * initializer with a label can throw only after `log`, in its pattern: the label then stands for the run that threw.
 *
 * A component `C_a_b` renders its snippets `a` and `b`, in this order. The template is in `Inner.svelte`; what an
 * exception does is observed around it: with a boundary on the client, and with `render` in a `try` statement on the
 * server.
 *
 * The known defects of the reference for const tags that are direct children of svelte:boundary in legacy mode
 * (sec-annex-f-const-boundary) are left to their own tests. The ones that this suite found are in the
 * tests boundary-pending-server, boundary-pending-declarations and boundary-failed-server (the server output of the snippets `failed` and
 * `pending` has neither const tags nor declaration tags), boundary-failed-declarations (the client output has no
 * declaration tags there), boundary-const-derived and boundary-declarations-dev (the client output has the const tags of a
 * boundary before its declaration tags) and forward-pattern-outer-dev (a read of a later const tag with a destructuring pattern
 * yields the value of an outer binding with this name).
 *
 * The abstract syntax of the template is that of `svelte/compiler` `parse`: only the parser is taken from
 * the reference.
 *
 *   node tools/lean-packages/10-template-tags-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-10-template-tags-11';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/** `on` is what the test observes: `views` the HTML and the runs, in `modes`; `error` the exception of the mount on
 *  one side; `mounts` only that the mount does not throw, with the HTML around the unspecified values. With
 *  `transformError`, `render` gets this option, and `views` are those of the server.
 *  @typedef {{ name: string, spec: string[], description: string, on: 'views' | 'error' | 'mounts', modes: string[],
 *    legacy?: boolean, dev?: boolean, transformError?: boolean, state?: [string, string][], template: string, steps?: string[] }} Case */

const S = {
	value: 'const.value',
	reactive: 'const.reactive',
	before: 'const.before-use',
	lazy: 'const.lazy',
	legacy: 'const.legacy-order',
	forward: 'const.forward-reference-runes',
	forwardLazy: 'const.forward-reference-runes.lazy',
	server: 'const.server',
	component: 'snippet.props.const-reference',
	boundary: 'snippet.props.boundary-const-reference',
	declOrder: 'decl.const-order'
};
const ALL = ['client', 'server', 'hydrate'];

/** The const tags of `values`, with nodes that read them before and after. */
const patterns = `<p>{a}|{b}|{c}|{d}|{e}|{f}</p>{@const { x: a, ['k' + n]: { y: b = a + 1 }, ...r } = o}{@const [c, , d = c + n, ...[e]] = xs}{@const { length: f } = xs}<p>{r.z}{r.x}</p>`;

/** @type {Case[]} */
const cases = [
	{
		name: 'patterns', spec: [S.value, S.before, S.reactive, S.server], on: 'views', modes: ALL,
		description: 'each name of an object or array pattern, with renamed and computed keys, default values, nested patterns, elisions and rest elements, has the value that destructuring gives it, in nodes before and after the tag, also after changes',
		state: [['n', '1'], ['o', "{ x: 1, k1: {}, k2: { y: 'K' }, z: 'Z' }"], ['xs', "['p', 'q']"]],
		template: `{#if n}${patterns}{/if}`,
		steps: ['n = 2', "xs = ['p', 'q', 's', 't', 'u']", "o = { x: 0, k2: { y: null }, z: 'Y' }; n = 2"]
	},
	{
		name: 'fragments', spec: [S.value, S.before, S.reactive, S.server], on: 'views', modes: ALL,
		description: 'const tags of the branches of an if block, of each items, of component content, of snippet props and of a boundary: each instance has its own values, the names shadow outer ones, and an item, a branch and an inner fragment read the outer tags',
		state: [['n', '1'], ['xs', '[3, 4]'], ['v', "'v'"]],
		template: `{#if n !== 3}{v}{@const v = n * 10}{#each xs as x, i}<li>{w}{v}</li>{@const w = x * v + i}{#if w !== 41}{@const v = 'big' + w}<b>{v}</b>{/if}{/each}{v}{:else}{@const v = 'else' + n}{v}{/if}{v}<C_a_children>{t}{@const t = n + 1}{#snippet a()}{@const t = 'a' + n}{t}{/snippet}</C_a_children><svelte:boundary>{t[0]}{@const t = [n, v]}{t[1]}</svelte:boundary>`,
		steps: ['n = 2', 'xs = [5, 4, 1]', 'xs = [5]; n = 3', "n = 1; v = 'w'"]
	},
	{
		name: 'runs', spec: [S.lazy, S.server, S.reactive], on: 'views', modes: ALL,
		description: 'the initializer of a const tag that is read by several nodes and other const tags runs once, and again once in an update in which one of its dependencies changed: not for a state variable that it does not read, a branch that it did not take, or another const tag whose new value is equal',
		state: [['n', '1'], ['m', '1'], ['z', '0']],
		template: `{#if true}{sum}{big}{@const dbl = log('dbl', n * 2)}{@const big = log('big', dbl !== 2)}{@const { s: sum } = log('sum', { s: big ? m : dbl })}{@const last = log('last', big)}<p>{dbl}{dbl}{big}{sum}{last}{z}</p>{/if}`,
		steps: ['z = 1', 'm = 5', 'n = 2', 'n = 3', 'n = 4', 'm = 6; n = 5', 'n = 5']
	},
	{
		name: 'runs-dev', spec: [S.lazy, S.server], on: 'views', modes: ALL, dev: true,
		description: 'in development mode, too, an initializer runs once at the creation and once per change of its dependencies, in each item of an each block',
		state: [['n', '1'], ['xs', '[1, 2]']],
		template: `{#each xs as x}{@const a = log('a' , x !== 1 ? n : 0)}{@const b = log('b', a + x)}<i>{b}{a}</i>{/each}`,
		steps: ['n = 7', 'xs = [1, 3]', 'xs = [1, 3, 0]']
	},
	{
		name: 'runs-throw', spec: [S.lazy, S.reactive], on: 'views', modes: ['client'],
		description: 'an initializer that throws has run, too: every later read, also in content that is created later, throws the same without another run, until a dependency changes',
		state: [['o', 'null'], ['z', '0']],
		template: `{#if true}{@const { p } = log('p', o)}<svelte:boundary>{p}{#snippet failed()}F{/snippet}</svelte:boundary><svelte:boundary>{p}{#snippet failed()}G{/snippet}</svelte:boundary>{#if z}<svelte:boundary><b>{p}</b>{#snippet failed()}H{/snippet}</svelte:boundary>{/if}{z}{/if}`,
		steps: ['z = 1', 'z = 0', 'z = 2', 'z = 0; o = { p: 7 }', 'z = 3', 'z = 4']
	},
	{
		name: 'runs-throw-update', spec: [S.lazy, S.reactive], on: 'views', modes: ['client', 'hydrate'],
		description: 'an initializer that throws in an update runs once in this update, although two boundaries read its const tag, and a boundary that is created later does not run it again',
		state: [['o', '{ p: 5 }'], ['z', '0']],
		template: `{#if true}{@const { p } = log('p', o)}<svelte:boundary>{p}{#snippet failed()}F{/snippet}</svelte:boundary><svelte:boundary><i>{p}</i>{#snippet failed()}G{/snippet}</svelte:boundary>{#if z}<svelte:boundary><b>{p}</b>{#snippet failed()}H{/snippet}</svelte:boundary>{/if}{z}{/if}`,
		steps: ['o = { p: 6 }', 'o = null', 'z = 1', 'z = 0; o = { p: 8 }', 'z = 2']
	},
	{
		name: 'legacy-order', spec: [S.legacy, S.value, S.server, S.reactive], on: 'views', modes: ALL, legacy: true,
		description: 'in legacy mode a const tag reads const tags that follow it, directly and through others, and the server runs the initializers in the order of LegacyTagOrder: the references of the first tag, in the order of their first occurrence, then the tag',
		state: [['n', '1'], ['xs', '[1, 2]']],
		template: `{#if n}{@const a = log('a', b + c)}{@const c = log('c', n)}{@const b = log('b', n * d)}{@const d = log('d', c + 1)}{@const e = log('e', n)}{a}|{b}|{c}|{d}|{e}{/if}{#each xs as x}{@const { p, q } = log('p', { p: r, q: x })}{@const [r] = log('r', [x * n])}<i>{p}{q}{r}</i>{/each}`,
		steps: ['n = 2', 'xs = [5]', 'xs = [5, 6]; n = 3']
	},
	{
		name: 'legacy-order-else', spec: [S.legacy, S.value], on: 'views', modes: ALL, legacy: true, dev: true,
		description: 'in legacy mode, development mode: the order also holds in an else branch that is created later, and tags that do not follow the ones that they reference stay in their order',
		state: [['on', 'true']],
		template: `{#if on}{@const x = log('x', 1)}{@const y = log('y', x + 1)}{x}{y}{:else}{@const z = log('z', y + 'z')}{@const x = log('x', 2)}{@const y = log('y', x * 3)}{z}{x}{y}{/if}`,
		steps: ['on = false', 'on = true']
	},
	{
		name: 'legacy-order-boundary-server', spec: [S.legacy, S.server], on: 'views', modes: ['server'], legacy: true,
		description: 'in legacy mode the order holds in the content of svelte:boundary (server; for the client see sec-annex-f-const-boundary)',
		state: [['n', '4']],
		template: `<svelte:boundary>{@const a = log('a', b + 1)}{@const b = log('b', n)}<p>{a}</p></svelte:boundary>`
	},
	{
		name: 'forward-dev', spec: [S.forward], on: 'error', modes: ['client'], dev: true,
		description: 'in runes mode, development mode, the initializer of a const tag that reads a later one throws a ReferenceError when the fragment is created, although nothing reads the first tag',
		state: [['n', '1']],
		template: `{#if n}{@const c = n}{@const a = c + b}{@const b = n}<p>ok</p>{/if}`
	},
	{
		name: 'forward-pattern-dev', spec: [S.forward], on: 'error', modes: ['client'], dev: true,
		description: 'in runes mode, development mode, the initializer of a const tag with a destructuring pattern that reads a later one with a destructuring pattern throws a ReferenceError',
		state: [['n', '1']],
		template: `{#each [n] as x}{@const { a } = { a: b }}{@const [b] = [x]}<p>{a}{b}</p>{/each}`
	},
	{
		// the reference fails: a defect that this suite found
		name: 'forward-pattern-outer-dev', spec: [S.forward], on: 'error', modes: ['client'], dev: true,
		description: 'the same when the enclosing scope declares the name of the later const tag, too: the name is that of the const tag, which is not initialized yet',
		state: [['n', '1'], ['b', '2']],
		template: `{#each [n] as x}{@const { a } = { a: b }}{@const [b] = [x]}<p>{a}{b}</p>{/each}`
	},
	{
		name: 'forward-server', spec: [S.forward, S.server], on: 'error', modes: ['server'],
		description: 'in runes mode the server throws a ReferenceError for a const tag that reads a later one',
		state: [['n', '1']],
		template: `{#if n}{@const a = b + 1}{@const b = n}<p>ok</p>{/if}`
	},
	{
		name: 'forward-not-read', spec: [S.forward, S.value], on: 'views', modes: ALL, dev: true,
		description: 'a reference to a later const tag that is not evaluated is no read, also on the server and in development mode',
		state: [['n', '1']],
		template: `{#if n}{@const a = n === 5 ? b : n}{@const b = n + 1}{@const c = n || b}<p>{a}{b}{c}</p>{/if}`,
		steps: ['n = 2', 'n = 3']
	},
	{
		name: 'forward-lazy', spec: [S.forwardLazy], on: 'mounts', modes: ['client'],
		description: 'outside development mode the client creates the fragment: a read of a later const tag is no exception, and the values that do not depend on it are right',
		state: [['n', '1']],
		template: `{#if n}<p>{c}{d}</p>{@const a = b + 1}{@const { e } = { e: b }}{@const c = n + 1}{@const b = c * 2}{@const d = b + c}<i>{a}</i><b>{e}</b><u>{b}</u>{/if}`
	},
	{
		name: 'component-reference', spec: [S.component], on: 'error', modes: ['client'],
		description: 'a snippet prop of a component element that reads a const tag of the content next to it throws a ReferenceError',
		state: [['n', '1']],
		template: `<C_children_a>{@const x = n + 1}{x}{#snippet a()}<p>{x}</p>{/snippet}</C_children_a>`
	},
	{
		name: 'component-reference-server', spec: [S.component], on: 'error', modes: ['server'],
		description: 'on the server a snippet prop of a component element that reads a const tag of the content next to it throws a ReferenceError',
		state: [['n', '1']],
		template: `<C_children_a>{@const [x] = [n + 1]}{x}{#snippet a()}{#if n}{x}{/if}{/snippet}</C_children_a>`
	},
	{
		name: 'component-nested', spec: [S.component, S.reactive], on: 'views', modes: ALL,
		description: 'a snippet prop of a component that is nested in the content reads the const tags of the outer content, and a reference in a snippet prop that is not evaluated is no exception',
		state: [['n', '1']],
		template: `<C_a_children>{@const x = n + 1}<C_a_children>{#snippet a()}<p>{x}{y}</p>{@const y = x * 2}{/snippet}{x}</C_a_children>{#snippet a()}{n === 5 ? x : 'a'}{/snippet}</C_a_children>`,
		steps: ['n = 2']
	},
	{
		name: 'boundary-failed', spec: [S.boundary, S.reactive, S.value], on: 'views', modes: ['client', 'hydrate'],
		description: 'the failed snippet of a boundary reads the const tags of the content: it has their current values when an update makes the content throw, and later',
		state: [['n', '1'], ['o', '{ p: { q: 0 } }']],
		template: `<svelte:boundary>{@const { x, y = x + 1 } = { x: n * 10 }}{@const z = y + x}<p>{o.p.q}{x}</p>{#snippet failed()}<b>{x}|{y}|{z}|{w}</b>{@const w = 'w' + z}{/snippet}</svelte:boundary>`,
		steps: ['n = 2', 'n = 3; o = {}', 'n = 4']
	},
	{
		name: 'boundary-failed-mount', spec: [S.boundary], on: 'views', modes: ['client'],
		description: 'the failed snippet reads the const tags when the content throws at its creation, also when a const tag that it does not read throws',
		state: [['n', '1'], ['o', 'null']],
		template: `<svelte:boundary>{@const x = n + 1}{@const bad = o.p}{bad}{#snippet failed()}{x}{/snippet}</svelte:boundary>`,
		steps: ['n = 2']
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-pending-server', spec: [S.boundary], on: 'views', modes: ['server'],
		description: 'the pending snippet of a boundary, which the server renders, reads the const tags of the content',
		state: [['n', '1']],
		template: `<svelte:boundary>{@const x = n + 1}<p>{x}</p>{#snippet pending()}<i>{x}</i>{/snippet}</svelte:boundary>`
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-failed-server', spec: [S.boundary], on: 'views', modes: ['server'], transformError: true,
		description: 'when the content throws on the server and `render` has `transformError`, the failed snippet reads the const tags of the content',
		state: [['n', '1'], ['o', 'null']],
		template: `<svelte:boundary>{@const { x } = { x: n + 1 }}<p>{o.p}</p>{#snippet failed()}<b>{x}</b>{/snippet}</svelte:boundary>`
	},
	{
		name: 'boundary-declaration-patterns', spec: [S.boundary, S.reactive], on: 'views', modes: ALL,
		description: 'declaration tags with patterns and with several declarators in the content of a boundary: state variables, values and deriveds, each with its value from the creation or its present value',
		state: [['n', '1'], ['o', "{ a: 2, b: ['q'] }"]],
		template: `<svelte:boundary>{let { a, b: [c] } = $state(o), s = $state(a + n)}{const [k, l = k + 1] = [n * 10], m = l + s}{const { d } = $derived({ d: s + n + k })}{@const { e } = { e: k + m + n }}<p>{a}|{c}|{s}|{k}|{l}|{m}|{d}|{e}</p></svelte:boundary>`,
		steps: ['n = 2', "o = { a: 5, b: ['r'] }"]
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-const-derived', spec: [S.value, S.reactive, S.declOrder], on: 'views', modes: ALL,
		description: 'a const tag of the content of a boundary reads a declaration tag with `$derived` that precedes it',
		state: [['n', '1']],
		template: `<svelte:boundary>{const d = $derived(n * 2)}{@const e = d + 1}<p>{e}</p></svelte:boundary>`,
		steps: ['n = 2']
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-declarations-dev', spec: [S.declOrder], on: 'views', modes: ALL, dev: true,
		description: 'in development mode, too, a const tag of the content of a boundary reads a declaration tag that precedes it',
		state: [['n', '1']],
		template: `<svelte:boundary>{const k = n * 10}{@const t = k + n}<p>{t}</p></svelte:boundary>`,
		steps: ['n = 2']
	},
	{
		name: 'boundary-declarations', spec: [S.boundary, S.reactive, S.value], on: 'views', modes: ALL,
		description: 'const tags and declaration tags of the content of a boundary, each of which reads the ones before it, and a failed snippet that reads a declaration with a value that is known at compile time',
		state: [['n', '1'], ['o', "{ p: 'q' }"]],
		template: `<svelte:boundary>{let c = $state(n)}{const k = n * 10}{@const t = c + k + n}{const d = $derived(t + n)}{const y = 42}<p>{c}|{k}|{t}|{d}|{o.p}</p>{#snippet failed()}<b>{y}</b>{/snippet}</svelte:boundary>`,
		steps: ['n = 2', 'o = null']
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-failed-declarations', spec: [S.boundary], on: 'views', modes: ['client'],
		description: 'the failed snippet of a boundary reads the declaration tags of the content, which keep their values when the content throws',
		state: [['n', '1'], ['o', "{ p: 'q' }"]],
		template: `<svelte:boundary>{let c = $state(n)}{const k = n * 10}{const d = $derived(c + n)}<p>{o.p}</p>{#snippet failed()}<b>{c}|{k}|{d}</b>{/snippet}</svelte:boundary>`,
		steps: ['n = 2', 'o = null', 'n = 3']
	},
	{
		// the reference fails: a defect that this suite found
		name: 'boundary-pending-declarations', spec: [S.boundary], on: 'views', modes: ['server'],
		description: 'the pending snippet of a boundary, which the server renders, reads the declaration tags of the content',
		state: [['n', '1']],
		template: `<svelte:boundary>{let c = $state(n)}{const k = c * 10}<p>{c}</p>{#snippet pending()}<i>{c}|{k}</i>{/snippet}</svelte:boundary>`
	}
];

// ---- the source ----------------------------------------------------------------------------------
/** The components of a template, by name: the snippets that each renders. @param {string} t */
const componentsOf = (t) => Object.fromEntries([...t.matchAll(/<(C_\w+)/g)].map(([, n]) => [n, n.split('_').slice(1)]));
/** @param {string[]} uses */
const childSource = (uses) =>
	`<script>\n\tlet { ${[...new Set(uses)].join(', ')} } = $props();\n</script>\n\n${uses.map((u) => `{@render ${u}?.()}`).join('')}\n`;
/** @param {Case} c */
const innerSource = (c) => {
	const lines = Object.keys(componentsOf(c.template)).map((n) => `import ${n} from './${n}.svelte';`);
	// the value of a state variable must not be known at compile time (snippet.props.const-reference)
	if (c.state) lines.push(`const initial = (value) => value;`);
	for (const [n, e] of c.state ?? []) lines.push(`let ${n} = ${c.legacy ? `initial(${e})` : `$state(initial(${e}))`};`);
	if (c.template.includes('log(')) lines.push(`const log = (label, value) => {`, `\tconsole.log(label);`, `\treturn value;`, `};`);
	if (c.steps) lines.push(`const steps = [`, ...c.steps.map((s) => `\t() => { ${s}; },`), `];`, `let step = 0;`);
	return (
		`<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n<section>${c.template}</section>\n` +
		(c.steps ? `<button onclick={() => steps[step++]()}>next</button>\n` : '')
	);
};
/** @param {string} s */
const assignments = (s) => s.split(';').map((a) => {
	const m = /^\s*(\w+) = (.*)$/.exec(a);
	if (!m) throw new Error(a);
	return [m[1], m[2].trim()];
});

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => ({
	fragment: convert(c.template, { filename: 'Inner.svelte', runes: !c.legacy }).component.fragment,
	state: c.state ?? [],
	components: componentsOf(c.template),
	legacy: c.legacy ?? false,
	dev: c.dev ?? false,
	transformError: c.transformError ?? false,
	steps: (c.steps ?? []).map(assignments)
}));
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['const-tags'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const UNSPECIFIED = '%unspecified%';
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const views = [...(c.modes.some((m) => m !== 'server') ? r.client : []), ...(c.modes.includes('server') ? [r.server] : [])];
	const throws = views.some((/** @type {any} */ v) => v.error);
	if (throws !== (c.on === 'error')) throw new Error(`${c.name}: ${q(r)}`);
	if (views.some((/** @type {any} */ v) => v.html?.includes(UNSPECIFIED)) !== (c.on === 'mounts')) throw new Error(`${c.name}: unspecified: ${q(r)}`);
	if (c.on === 'views' && c.modes.length > 1 && r.client.length !== (c.steps?.length ?? 0) + 1) throw new Error(`${c.name}: steps`);
	const page = (/** @type {string} */ html) => `<section>${html}</section>${c.steps ? '<button>next</button>' : ''}`;
	const options = `compileOptions: { runes: ${!c.legacy}, dev: ${c.dev ?? false} }`;
	const fields = [];
	let kind = 'runtime';
	let main = innerSource(c);
	if (c.on === 'error') {
		files.set(`${c.name}/Inner.svelte`, main);
		if (c.modes[0] === 'server') {
			kind = 'ssr';
			main = `<script>\n\timport { render } from 'svelte/server';\n\timport Inner from './Inner.svelte';\n\tlet result;\n\ttry {\n\t\tresult = render(Inner).body;\n\t} catch (e) {\n\t\tresult = e.name;\n\t}\n</script>\n\n<p>{result}</p>\n`;
			fields.push(options, `html: ${q(`<p>${r.server.error}</p>`)}`);
		} else {
			main = `<script>\n\timport Inner from './Inner.svelte';\n</script>\n\n<svelte:boundary>\n\t<Inner />\n\t{#snippet failed(e)}<p>{e.name}</p>{/snippet}\n</svelte:boundary>\n`;
			fields.push(`modes: ["client"]`, options, `html: ${q(`<p>${r.client[0].error}</p>`)}`);
		}
	} else if (c.transformError) {
		files.set(`${c.name}/Inner.svelte`, main);
		kind = 'ssr';
		main = `<script>\n\timport { render } from 'svelte/server';\n\timport Inner from './Inner.svelte';\n\tlet result;\n\ttry {\n\t\tresult = render(Inner, { transformError: (e) => ({ name: e.name }) }).body;\n\t} catch (e) {\n\t\tresult = e.name;\n\t}\n</script>\n\n{@html result}\n`;
		fields.push(options, `html: ${q(page(r.server.html))}`);
	} else if (c.on === 'mounts') {
		const parts = page(r.client[0].html).split(UNSPECIFIED);
		fields.push(`modes: ["client"]`, options);
		fields.push(`test({ assert, target }) {\n\t\t// the text between these parts is unspecified\n\t\tlet at = 0;\n\t\tfor (const part of ${q(parts.map((p) => p.replace(/^[^<]*/, '')))}) {\n\t\t\tconst i = target.innerHTML.replace(/<!--.*?-->/g, '').indexOf(part, at);\n\t\t\tassert.ok(i >= at, part);\n\t\t\tat = i + part.length;\n\t\t}\n\t}`);
	} else {
		if (c.modes.length < 3) fields.push(`modes: ${q(c.modes)}`);
		fields.push(options);
		const client = c.modes.some((m) => m !== 'server');
		if (client) fields.push(`html: ${q(page(r.client[0].html))}`);
		if (c.modes.includes('server')) {
			fields.push(`ssrHtml: ${q(page(r.server.html))}`);
			if (r.server.log.length) fields.push(`testServer({ assert, logs }) {\n\t\tassert.deepEqual(logs, ${q(r.server.log)});\n\t}`);
		}
		if (client && (c.steps || r.client[0].log.length)) {
			const sorted = (/** @type {any} */ s) => q([...s.log].sort());
			const logged = c.template.includes('log(');
			const body = logged ? [`assert.deepEqual(logs.splice(0).sort(), ${sorted(r.client[0])});`] : [];
			body.push(`const next = (html${logged ? ', runs' : ''}) => {`, `\tflushSync(() => target.querySelector('button').click());`, `\tassert.htmlEqual(target.querySelector('section').innerHTML, html);`);
			if (logged) body.push(`\tassert.deepEqual(logs.splice(0).sort(), runs);`);
			body.push(`};`);
			for (const s of r.client.slice(1)) body.push(`next(${q(s.html)}${logged ? `, ${sorted(s)}` : ''});`);
			fields.push(`test({ assert, target, flushSync${logged ? ', logs' : ''} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}`);
		}
	}
	files.set(`${c.name}/main.svelte`, main);
	for (const [n, uses] of Object.entries(componentsOf(c.template))) files.set(`${c.name}/${n}.svelte`, childSource(uses));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-11.js from the Lean model \`const-tags\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.description[0].toUpperCase()}${c.description.slice(1)} (generated from the Lean model)`)},\n\tkind: ${q(kind)},\n` +
			fields.map((f) => `\t${f}`).join(',\n') +
			`\n});\n`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: ${cases.length} tests`);
}
