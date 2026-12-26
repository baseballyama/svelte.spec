#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-06) for rendered snippets
 * from the Lean model `svelte-model snippet-instances`
 * (formal/lean/SvelteRender/Pkg10TemplateTags06*.lean), whose definitions the theorems of the package
 * are about: what a render tag shows and where, parameters and their updates, the state and the effects
 * of each instance of a body, what the body and the arguments see, and the server output.
 *
 * Every expected value is one of the model: the HTML after the mount and after each click, for each
 * click which elements of the document are elements that existed before it (`kept`: their former
 * positions, -1 for a new element), the runs (`+v`) and teardowns (`-v`) of the attachments in each
 * step, and the server output. The order in which the effects of one step run is not compared (it is not
 * a subject of the package); the log of a step is sorted.
 *
 * The abstract syntax of the template is that of `svelte/compiler` `parse`: only the parser is taken from
 * the reference.
 *
 *   node tools/lean-packages/10-template-tags-06.js [--check]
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
const KEY = '90-formal-pkg-10-template-tags-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/** @typedef {{ name: string, spec: string[], description: string, state?: Record<string, string>, template: string, clicks?: number[] }} Case */

/** The spec ids of the package that a case can cover, by short names. */
const S = {
	renders: 'render.renders',
	args: 'render.args-reactive',
	server: 'render.server',
	body: 'snippet.render.body',
	instances: 'snippet.render.instances',
	values: 'snippet.params.values',
	reactive: 'snippet.params.reactive',
	sserver: 'snippet.server',
	closure: 'snippet.scope.closure',
	hoisting: 'snippet.scope.hoisting',
	recursion: 'snippet.scope.recursion'
};
/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;

/** @type {Case[]} */
const cases = [
	// ---- the place and the content of a render tag, and its callee ----
	{
		name: 'place', spec: [S.renders, S.body, S.server, S.sserver],
		description: 'render tags between siblings, first and last in elements, adjacent, and in a branch and an item show the body at their position',
		state: { a: "'1'" },
		template: `{#snippet s(p)}<i>{p}</i>{p}{/snippet}{#snippet none()}{/snippet}
<p>x{@render s(a)}y</p><p>{@render s('f')}<b>m</b>{@render s('l')}</p>{@render s('r')}{@render s('t')}{@render none()}<u>e</u>
{#if a}<p>{@render s('if')}</p>{/if}{#each [1, 2] as n}{@render s(n)}<hr />{/each}${button("a = '2'")}`,
		clicks: [0]
	},
	{
		name: 'callee', spec: [S.renders, S.server],
		description: 'callees that are member expressions, conditional and logical expressions, const tags and parameters evaluate to the snippet that is rendered',
		state: { f: 'true', n: '1' },
		template: `{#snippet a(p)}<i>a{p}</i>{/snippet}{#snippet b(p)}<b>b{p}</b>{/snippet}
{#snippet call(s, p)}<p>{@render s(p)}{@render s?.(p + 1)}</p>{/snippet}
{#if true}{@const o = { x: a, y: { z: b } }}{@const l = [a, b]}{@render o.x(1)}{@render o.y.z(2)}{@render l[1](3)}{@render (f ? a : b)(n)}{@render (f && b || a)(n)}{@render o.none?.(4)}{@render call(f ? b : a, n)}{/if}
${button('n = 2')}${button('f = false')}`,
		clicks: [0, 1, 0]
	},
	{
		name: 'callee-same', spec: [S.renders, S.args],
		description: 'a callee that reads other values but evaluates to the same snippet, with new arguments, keeps the content',
		state: { n: '1' },
		template: `{#snippet a(p)}<i {@attach probe('a')}>{p}</i>{/snippet}{#snippet b(p)}<b {@attach probe('b')}>{p}</b>{/snippet}
{@render (n < 3 ? a : b)(n)}${button('n += 1')}`,
		clicks: [0, 0, 0]
	},
	// ---- parameters ----
	{
		name: 'missing-argument', spec: [S.values, S.sserver, S.server],
		description: 'parameters take the arguments in order; one without an argument is undefined, and more arguments are ignored',
		template: `{#snippet s(a, b, c)}<i>{a}|{b}|{c}|{a === undefined}{b === undefined}{c === undefined}</i>{/snippet}
{@render s()}{@render s(1)}{@render s(1, 2)}{@render s(1, 2, 3)}{@render s(1, 2, 3, 4)}{@render s(undefined, null, 0)}`
	},
	{
		name: 'parameter-scope', spec: [S.values, S.closure],
		description: 'an argument is evaluated in the scope of the render tag, and a parameter shadows the bindings of the snippet block',
		state: { a: "'outer a'", b: "'outer b'" },
		template: `{#snippet s(b, a)}<i>{a}/{b}</i>{/snippet}{#each ['item'] as a}{@const b = a + '!'}{@render s(a, b)}{/each}{@render s(a, b)}{@render s(b)}${button("a = 'new a'")}`,
		clicks: [0]
	},
	{
		name: 'parameter-patterns', spec: [S.values, S.sserver, S.reactive],
		description: 'default values and destructuring patterns, before and after the arguments change',
		state: { n: '1', o: '{ x: 1, y: [2, 3] }', u: 'undefined' },
		template: `{#snippet s(a, b = a + n, { x, y: [y, z = 'z'], w = a } = { x: 'd', y: ['e'] })}<i>{a},{b},{x},{y},{z},{w}</i>{/snippet}
{@render s(n)}{@render s(n, u, o)}{@render s(n, 5, { x: n, y: [n], w: 0 })}${button('n += 1')}${button("u = 'u'")}${button("o = { x: 'o', y: ['p'] }")}`,
		clicks: [0, 1, 2]
	},
	{
		name: 'reactive', spec: [S.args, S.reactive],
		description: 'every part of the body that reads a parameter is updated in place: text, tests, collections, arguments and attachments',
		state: { a: '1', b: "'b'" },
		template: `{#snippet inner(q)}<u>{q}</u>{/snippet}
{#snippet s(p, r)}<p {@attach probe(p)}>{p}{#if p > 1}<b>{p}</b>{:else}<i>{p}</i>{/if}{#each [p, r] as x}<em>{x}</em>{/each}{@render inner(p + r)}</p>{/snippet}
{@render s(a, b)}{@render s(5, a)}${button('a += 1')}${button("b = 'c'")}`,
		clicks: [0, 0, 1]
	},
	{
		name: 'reactive-expressions', spec: [S.args, S.reactive],
		description: 'arguments that are members and computations of state; the body has a const tag and a state variable that the updates keep',
		state: { o: '{ x: 1 }', k: '2' },
		template: `{#snippet s(p)}{@const d = p * 2}{let own = $state(p)}<i>{p} {d} {own}</i>${button('own += 10', 'own')}{/snippet}
{@render s(o.x + k)}${button('k += 1')}${button('o = { x: 7 }')}`,
		clicks: [0, 1, 2, 0]
	},
	{
		name: 'reactive-nested', spec: [S.args, S.reactive, S.instances],
		description: 'render tags in items, branches and elements keep their content, with its state, while the blocks around them stay, when the arguments and other parts of the blocks change',
		state: { a: '1', xs: '[1, 2]', on: 'true' },
		template: `{#snippet s(p)}{let n = $state(0)}<em {@attach probe(p)}>{p}{n}${button('n += 1')}{#if p > 2}<b>{p}</b>{/if}</em>{/snippet}
{#if a}<div>{a}{#each xs as x}<section>{#if on}{@render s(x + a)}{:else}<u>{x}</u>{/if}</section>{/each}</div>{/if}${button('a += 1', 'a')}${button('xs = [5, 2, 3]', 'xs')}${button('on = !on', 'on')}`,
		clicks: [1, 2, 3, 0, 5, 2]
	},
	// ---- instances ----
	{
		name: 'instances', spec: [S.instances],
		description: 'three renders of a snippet have their own elements, state and effects: a change in one runs no effect of the others',
		template: `{#snippet s(p)}{let n = $state(0)}<p {@attach probe(p + n)}>{p}{n}${button('n += 1')}</p>{/snippet}
{@render s('a')}{@render s('b')}<div>{@render s('c')}</div>`,
		clicks: [1, 1, 2, 0]
	},
	{
		name: 'instances-each', spec: [S.instances, S.reactive],
		description: 'the renders in the items of an each block have their own state, which they keep when items are added and removed',
		state: { xs: "['a', 'b']" },
		template: `{#snippet s(p)}{let n = $state(0)}<li {@attach probe(p)}>{p}{n}${button('n += 1')}</li>{/snippet}
{#each xs as x}{@render s(x)}{/each}${button("xs = ['a', 'c', 'd']", 'more')}${button("xs = ['e']", 'less')}`,
		clicks: [1, 2, 2, 4, 1]
	},
	{
		name: 'instances-nested', spec: [S.instances, S.closure],
		description: 'a snippet block in a snippet body: each instance of the outer body has its own inner snippet, which reads the state of that instance',
		template: `{#snippet outer(p)}{let n = $state(0)}{#snippet inner(q)}{let m = $state(0)}<i {@attach probe(p + q + n)}>{p}{q}{n}{m}</i>${button('n += 1', 'n')}${button('m += 1', 'm')}{/snippet}{@render inner(1)}{@render inner(2)}{/snippet}
{@render outer('a')}{@render outer('b')}`,
		clicks: [0, 3, 5, 2]
	},
	{
		name: 'instances-destroyed', spec: [S.instances],
		description: 'when the content of one render tag is destroyed only its effects are torn down, and a new render has new state',
		state: { on: 'true' },
		template: `{#snippet s(p)}{let n = $state(0)}<p {@attach probe(p)}>{p}{n}${button('n += 1')}</p>{/snippet}
{#if on}{@render s('a')}{/if}{@render s('b')}${button('on = !on')}`,
		clicks: [0, 1, 2, 1]
	},
	// ---- scopes ----
	{
		name: 'closure', spec: [S.closure, S.sserver],
		description: 'the body reads the instance script, the items, indexes and const tags of the fragments around the block, and names of its own fragment',
		state: { a: '1', xs: '[1, 2]' },
		template: `{#each xs as x, i}{@const c = x * 10 + a}{#if c}{@const d = c + 1}{let e = $state(100)}{#snippet s()}<i>{a} {x} {i} {c} {d} {e}{#if e}{e + d}{/if}</i>{/snippet}<div>{@render s()}</div>{@render s()}${button('e += 1', 'e')}{/if}{/each}
${button('a += 1')}${button('xs = [3, 2, 1]')}`,
		clicks: [2, 1, 3]
	},
	{
		// the reference fails: sec-annex-f-element-snippet-declarations
		name: 'closure-element', spec: [S.closure, 'decl.state'],
		description: 'a snippet block in an element reads the state that a declaration tag of the fragment around the element declares',
		template: `{#if true}{let n = $state(0)}<div>{#snippet s()}<i>{n}</i>{/snippet}{@render s()}</div>${button('n += 1')}{/if}`,
		clicks: [0]
	},
	{
		name: 'closure-lexical', spec: [S.closure, S.renders],
		description: 'a free name of the body is the binding at the snippet block, not the one at the render tag',
		state: { a: "'block'" },
		template: `{#snippet s()}<i>{a}{@render t()}</i>{/snippet}{#snippet t()}<b>outer t</b>{/snippet}
{#each ['tag'] as a}{#snippet t()}<b>inner t{a}</b>{/snippet}{@render s()}{@render t()}{/each}${button("a = 'changed'")}`,
		clicks: [0]
	},
	{
		name: 'closure-passed', spec: [S.closure, S.instances],
		description: 'a snippet that is an argument reads the bindings at its own block wherever it is rendered, and shows the state there',
		state: { a: '1' },
		template: `{#snippet wrap(content, a)}<p>{a}{@render content('w')}</p>{/snippet}
{#if true}{let n = $state(0)}{#snippet c(p)}<i>{p}{a}{n}</i>{/snippet}{@render wrap(c, 'own')}{@render c('d')}${button('n += 1')}{/if}${button('a += 1')}`,
		clicks: [0, 1]
	},
	{
		name: 'hoisting', spec: [S.hoisting, S.sserver],
		description: 'render tags and expressions before the snippet block, in its fragment and in fragments nested in it',
		state: { a: '1' },
		template: `{@render s(1)}{#if s}<em>s</em>{/if}<p><b>{@render s(2)}</b></p>{#if a}{@render s(a)}{#each [4, 5] as n}{@render s(n)}{/each}{/if}{#snippet user()}{@render s(6)}{/snippet}{@render user()}
{#snippet s(p)}<i>{p}</i>{/snippet}<div>{@render t()}{@render (a > 1 ? t : s)(7)}{#snippet t()}<u>t{@render s(8)}</u>{/snippet}</div>${button('a += 1')}`,
		clicks: [0]
	},
	{
		name: 'hoisting-declarations', spec: [S.hoisting],
		description: 'const tags and declaration tags before the snippet block refer to the snippet',
		state: { a: '1' },
		template: `{#if true}{@const f = s}{@const o = { x: a > 1 ? t : s }}{let g = $state(s)}{@render f('f')}{@render o.x('o')}{@render g('g')}${button('g = t', 'g')}{#snippet s(p)}<i>{p}{a}</i>{/snippet}{#snippet t(p)}<b>{p}{a}</b>{/snippet}{/if}${button('a += 1')}`,
		clicks: [0, 1]
	},
	{
		name: 'recursion', spec: [S.recursion, S.sserver],
		description: 'a snippet that renders itself with a smaller argument, and one that renders a tree, before and after a change of the depth',
		state: { n: '2', t: "[['a', []], ['b', [['c', []]]]]" },
		template: `{#snippet down(k)}<i>{k}{#if k > 0}{@render down(k - 1)}{/if}</i>{/snippet}
{#snippet tree(ns)}<ul>{#each ns as v}<li>{v[0]}{@render tree(v[1])}</li>{/each}</ul>{/snippet}
{@render down(n)}{@render tree(t)}${button('n += 1')}${button('n = 0')}${button("t = [['a', [['x', []]]]]")}`,
		clicks: [0, 1, 2]
	},
	{
		name: 'recursion-mutual', spec: [S.recursion, S.instances],
		description: 'two snippets of one fragment that render each other; every level has its own state',
		state: { n: '3' },
		template: `{#snippet even(k)}{let s = $state(0)}<i>e{k}{s}${button('s += 1')}{#if k > 0}{@render odd(k - 1)}{/if}</i>{/snippet}
{#snippet odd(k)}<b>o{k}{#if k > 0}{@render even(k - 1)}{/if}</b>{/snippet}
{@render odd(n)}${button('n += 1')}`,
		clicks: [0, 1, 2]
	},
	{
		name: 'recursion-shadowed', spec: [S.recursion, S.values],
		description: 'a parameter with the name of a snippet hides the snippet in the body, and the name in an inner block is the inner snippet',
		template: `{#snippet a(b)}<i>{@render b(1)}</i>{/snippet}{#snippet b(p)}<b>{p}</b>{/snippet}{#snippet c(p)}<u>{p}</u>{/snippet}
{@render a(c)}{@render a(b)}{#if true}{#snippet b(p)}<s>{p}{#if p > 1}{@render b(p - 1)}{/if}</s>{/snippet}{@render b(2)}{@render a(b)}{/if}`
	}
];

const sourceOf = (/** @type {Case} */ c) =>
	`<script>\n\tconst probe = (v) => () => {\n\t\tconsole.log('+' + v);\n\t\treturn () => console.log('-' + v);\n\t};\n` +
	Object.entries(c.state ?? {}).map(([n, e]) => `\tlet ${n} = $state(${e});\n`).join('') +
	`</script>\n\n${c.template}\n`;

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => ({
	fragment: convert(sourceOf(c), { filename: 'main.svelte', runes: true }).component.fragment,
	state: Object.entries(c.state ?? {}),
	clicks: c.clicks ?? []
}));
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['snippet-instances'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || typeof r.server !== 'string') throw new Error(`${c.name}: ${q(r)}`);
	for (const s of r.steps) if (s.error) throw new Error(`${c.name}: ${s.error}`);
	const steps = r.steps;
	const body = [`assert.deepEqual(logs.splice(0).sort(), ${q([...steps[0].log].sort())});`];
	if (steps.length > 1) {
		body.push(
			`const all = () => [...target.querySelectorAll('*')];`,
			`const click = (n, html, kept, log) => {`,
			`\tconst before = all();`,
			`\tflushSync(() => target.querySelectorAll('button')[n].click());`,
			`\tassert.htmlEqual(target.innerHTML, html);`,
			`\tassert.deepEqual(all().map((e) => before.indexOf(e)), kept);`,
			`\tassert.deepEqual(logs.splice(0).sort(), log);`,
			`};`
		);
		(c.clicks ?? []).forEach((n, i) => {
			const [old, now] = [steps[i], steps[i + 1]];
			const kept = now.ids.map((/** @type {number} */ id) => old.ids.indexOf(id));
			body.push(`click(${n}, ${q(now.html)}, ${q(kept)}, ${q([...now.log].sort())});`);
		});
	}
	const args = steps.length > 1 ? 'assert, target, logs, flushSync' : 'assert, logs';
	files.set(`${c.name}/main.svelte`, sourceOf(c));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-06.js from the Lean model \`snippet-instances\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.description[0].toUpperCase()}${c.description.slice(1)} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			`\tcompileOptions: { runes: true },\n\thtml: ${q(steps[0].html)},\n\tssrHtml: ${q(r.server)},\n` +
			`\ttest({ ${args} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n});\n`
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
