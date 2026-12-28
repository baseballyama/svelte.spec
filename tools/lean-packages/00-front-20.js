#!/usr/bin/env node
/**
 * Work package 00-front-20: a component in legacy mode, from the source text to the DOM
 * (conformance.profile.legacy).
 *
 * Runs `svelte-model pkg-00-front-20` (formal/lean/SvelteElements/Pkg00Front20Command.lean, Annex D) and
 * writes tests/suite/90-formal-pkg-00-front-20. The model constructs the abstract syntax from the source
 * text, decides whether the compiler accepts it, determines the mode, and gives what the DOM shows after
 * `mount` and after each click.
 *
 *   node tools/lean-packages/00-front-20.js            write the tests
 *   node tools/lean-packages/00-front-20.js --check    compare them with the files (exit code 1 on a difference)
 *
 * SVELTE_MODEL_BIN selects another `svelte-model` executable.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { a11yExtras } from '../lean-check/a11y.js';
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, namedReferences, runAst, BIN } from '../lean-syntax/front.js';
import { syntaxOf } from './lib/00-front-12-inputs.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-00-front-20';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';
const LEGACY = 'conformance.profile.legacy';

/** @typedef {{ name: string, spec: string[], what: string, source: string, options: any, clicks?: number[], modes?: string[] }} Case */
/** @type {Case[]} */
const cases = [];

/** @param {string} body @param {string} template @param {string} [module] */
const script = (body, template, module) =>
	(module ? `<script module>\n${module.replace(/^/gm, '\t')}\n</script>\n\n` : '') +
	`<script>\n${body.replace(/^/gm, '\t')}\n</script>\n\n${template}\n`;

/**
 * A component that runs.
 * @param {string} name @param {string[]} spec @param {string} what @param {string} source
 * @param {number[]} clicks @param {any} [options]
 * @param {string[]} [modes] the modes of the test, where the module script has state that outlives an instance
 */
const runs = (name, spec, what, source, clicks, options = {}, modes) =>
	cases.push({ name: `run-${name}`, spec: [LEGACY, ...spec], what, source, options, clicks, modes });

// ---- run-*: each case has one construct of Annex B that the others do not have ------------------
runs('functions', ['legacy.state.classification'], 'Functions that read and assign legacy state, with a parameter',
	script("let n = 1;\nconst twice = (x) => x + x;\nfunction read(x) {\n\treturn n + x;\n}\nfunction set(v) {\n\tn = v;\n\tn += 1;\n}",
		'<button on:click={() => set(5)}>a</button>\n<button on:click={() => (n = twice(n))}>b</button>\n<p>{n}</p>\n<p>{twice(n)}</p>\n<p>{read(3)}</p>'),
	[0, 1], { runes: false });

{
	// the same source text with the two values of the option: in runes mode the variables are plain
	const source = script("let o = { n: 1, in: { m: 'x' } };\nlet other = 7;\nconst c = [1, 2];",
		"<button onclick={() => (o.n = o.n + 1)}>a</button>\n<button onclick={() => { o.in.m += 'y'; c[1] = 9; }}>b</button>\n<button onclick={() => (other = 8)}>c</button>\n<p>{o.n}</p>\n<p>{o.in.m}</p>\n<p>{c[1]}</p>\n<p>{other}</p>");
	runs('members-false', ['legacy.state.const-mutation'], 'Mutations of let and const bindings with the runes option false', source, [0, 1, 2], { runes: false });
	runs('members-true', [], 'The same mutations with the runes option true update nothing', source, [0, 1, 2], { runes: true });
}

// The text of `m` is a call, which the reference evaluates apart from the other texts: it evaluates `{m}` again
// together with `{n}`, although no signal that `{m}` read changed (markup.expression-tag.static).
runs('module', ['legacy.state.module-script'], 'A variable of the module script is not reactive, and one of the instance script is',
	script('let n = m;\nconst same = (x) => x;', '<button on:click={() => (m = 5)}>a</button>\n<button on:click={() => (n = m)}>b</button>\n<p>{same(m)}</p>\n<p>{n}</p>', 'let m = 1;'),
	[0, 1], {}, ['client']);

runs('method', ['legacy.state.method-call'], 'A method call does not invalidate; an assignment of the binding to itself does',
	script('let list = [1, 2];', '<button on:click={() => list.push(3)}>a</button>\n<button on:click={() => (list = list)}>b</button>\n<button on:click={() => { list.pop(); list.fill(4); list = list; }}>c</button>\n{#each list as x}<p>{x}</p>{/each}'),
	[0, 1, 2]);

runs('each-item', ['legacy.state.each-item-assign'], 'Assignments to the item of nested each blocks and to a property of it',
	script("let rows = [{ n: 1, xs: [1, 2] }, { n: 2, xs: [3] }];",
		"{#each rows as row}<button on:click={() => (row.n += 10)}>a</button><p>{row.n}</p>{#each row.xs as x}<button on:click={() => (x = 0)}>b</button><p>{x}</p>{/each}{/each}\n<p>{rows[1].xs[0] + rows[0].n}</p>"),
	[0, 2, 4, 3]);

runs('statements', ['legacy.reactive.topological', 'legacy.reactive.rerun'], 'Reactive statements of every form, in another order than that of the source text',
	script("export let n = 1;\nlet o = { k: 2 };\nlet idle = 0;\nlet sum;\n$: console.log(sum + idle);\n$: {\n\tsum = twice + o.k;\n}\n$: twice = n + n;",
		'<button on:click={() => (n += 1)}>a</button>\n<button on:click={() => (o.k = 10)}>b</button>\n<button on:click={() => (idle = 0)}>c</button>\n<button on:click={() => (sum = 0)}>d</button>\n<p>{sum}</p>\n<p>{twice}</p>'),
	[0, 1, 2, 3, 0]);

runs('compound', ['legacy.reactive.self-invalidation'], 'A reactive statement that reads the binding that it assigns',
	script('let n = 1;\nlet total = 0;\n$: total += n;', '<button on:click={() => (n = 5)}>a</button>\n<button on:click={() => (total = 100)}>b</button>\n<p>{total}</p>'),
	[0, 1, 0]);

// A binding with two writers, and a chain: the handler of the first button invalidates only `a`, from which the
// other statements run; the one of the third button invalidates what no statement reads.
runs('writers', ['legacy.reactive.topological', 'legacy.reactive.rerun', 'legacy.reactive.once-per-flush'], 'Two reactive statements that assign one binding, and a chain of statements after them',
	script('let a = 1;\nlet b = 10;\nlet x;\nlet z = 0;\n$: console.log(y);\n$: y = x + 1;\n$: x = a;\n$: x = b;',
		'<button on:click={() => (a = 2)}>a</button>\n<button on:click={() => (b = 20)}>b</button>\n<button on:click={() => (z = 5)}>c</button>\n<button on:click={() => { a = 3; b = 30; }}>d</button>\n<p>{x}</p>\n<p>{y}</p>\n<p>{z}</p>'),
	[0, 1, 2, 3]);

runs('conditional', [], 'A conditional expression that reads another binding after an event',
	script("let a = 0;\nlet b = 'x';\nlet c = 'y';", "<button on:click={() => (a = a ? 0 : 1)}>a</button>\n<button on:click={() => (b += 'b')}>b</button>\n<button on:click={() => (c += 'c')}>c</button>\n<p>{a ? b : c}</p>"),
	[1, 0, 2, 1, 0]);

runs('store', ['legacy.state.classification'], 'A store subscription that a handler assigns and a reactive statement reads',
	script("import { writable } from 'svelte/store';\nconst s = writable(1);\nlet d;\n$s;\n$: d = $s + 1;", '<button on:click={() => ($s = $s + 4)}>a</button>\n<p>{$s}</p>\n<p>{d}</p>'),
	[0, 0]);

runs('select', ['legacy.state.select-indirect'], 'A mutation of the binding of a select updates what its options read',
	script("let items = [{ t: 'a' }, { t: 'b' }];\nlet sel = items[0];",
		"<select bind:value={sel}>{#each items as i}<option value={i}>{i.t}</option>{/each}</select>\n<button on:click={() => (sel.t = 'z')}>a</button>\n<button on:click={() => (items = items)}>b</button>\n{#each items as i}<p>{i.t}</p>{/each}\n<p>{sel.t}</p>"),
	[0, 1]);

runs('element', ['legacy.state.assignment'], 'The tag of svelte:element in a marked component',
	script("export let tag = 'b';\nlet n = 1;", "<button on:click={() => (tag = 'i')}>a</button>\n<svelte:element this={tag} data-tag />\n<button on:click={() => (n = 2)}>b</button>\n<p>{tag + n}</p>"),
	[1, 0]);

runs('options-element', [], 'runes={false} in svelte:options wins over the option',
	'<svelte:options runes={false} />\n\n' + script('export let n = 1;\nlet m;\n$: m = n + 1;', '<button on:click={() => (n = 4)}>a</button>\n<p>{m}</p>'),
	[0], { runes: true });

// ---- accept-* / reject-*: what legacy mode permits and runes mode forbids ------------------------
{
	/** @type {Array<[string, string, string]>} */
	const forms = [
		['export-let', script('export let n = 1;', '<p>{n}</p>'), 'export let'],
		['reactive', script('let n = 1;\n$: console.log(n);', '<button on:click={() => (n = 2)}>{n}</button>'), 'a reactive statement'],
		['props-object', '<p>{$$props.a}</p>\n', '$$props'],
		['rest-props', '<p>{$$restProps.a}</p>\n', '$$restProps'],
		['before-update', script("import { beforeUpdate } from 'svelte';\nbeforeUpdate(() => {});", '<p>a</p>'), 'an import of beforeUpdate'],
		['each-item', script('let xs = [1];', '{#each xs as x}<button onclick={() => (x = 2)}>{x}</button>{/each}'), 'an assignment to the item of an each block'],
		['unquoted-chunks', '<p title=a{1}>a</p>\n', 'an unquoted attribute value of two chunks'],
		['sequence', '<p title={(1), 2}>a</p>\n', 'a sequence expression as an attribute value'],
		['space-if', '{ #if true}<p>a</p>{/if}\n', 'white space before the # of an if block'],
		['space-key', '{ #key 1}<p>a</p>{/key}\n', 'white space before the # of a key block'],
		['space-await', '{ #await 1}<p>a</p>{ :then x}<p>{x}</p>{/await}\n', 'white space before the # and the : of an await block']
	];
	// in legacy mode the name of a rune is an ordinary `$` name, with the error of one that has no store
	for (const runes of [false, true])
		cases.push({ name: `rune-name-${runes}`, spec: [LEGACY], what: `the name of a rune that is not called with the runes option ${runes}`, source: '<p>{$state}</p>\n', options: { runes } });
	// what both modes reject (`legacy_space`, `legacy_sequence`)
	for (const [name, source, what] of [
		['each', '{ #each [1] as x}<p>{x}</p>{/each}\n', 'white space before the # of an each block'],
		['attach', "<script>\n\timport Child from './Child.svelte';\n</script>\n\n<Child {@attach 1, () => {}} />\n", 'a sequence expression in an attachment of a component']
	])
		cases.push({ name: `reject-both-${name}`, spec: [LEGACY], what: `${what} with the runes option false`, source, options: { runes: false } });
	for (const [name, source, what] of forms)
		for (const runes of [false, true])
			cases.push({ name: `${runes ? 'reject' : 'accept'}-${name}`, spec: [LEGACY], what: `${what} with the runes option ${runes}`, source, options: { runes } });
	cases.push({
		name: 'reject-cycle',
		spec: [LEGACY, 'legacy.reactive.cycle'],
		what: 'reactive statements that depend on each other in a cycle',
		source: script('let a;\nlet b;\n$: a = b;\n$: b = a;', '<p>{a}</p>'),
		options: {}
	});
}

// ---- the model ---------------------------------------------------------------------------------
/** No answer of the parsers for declaration tags and snippets: the source texts have none. */
const NO_PARSER = { statements: [], typeParameters: [], parameters: [], annotations: [] };

const convs = cases.map((c) => convert(c.source, c.options));
const front = cases.map((c, k) => {
	const it = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...it, declarations: declarations(c.source, it) };
});
const asts = await runAst(front, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const items = cases.map((c, k) => {
	if (!asts[k].ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(asts[k])}`);
	const { component } = asts[k];
	const input = codesInput({ ...convs[k], component, ...rekey(component, convs[k].syntax, convs[k].static) }, c.source, c.options, { filename: FILENAME, warnings: [] });
	const { externals } = astItem(c.source);
	return {
		note: { item: { source: c.source, ts: false, externals, parser: NO_PARSER, parserTs: NO_PARSER }, typed: [] },
		selfClosing: [],
		facts: {
			...input,
			renderer: a11yExtras(input.component, c.options, [], FILENAME).renderer,
			side: sideTable(c.source),
			es: extInput(input, c.source).es,
			...syntaxOf(c.source)
		},
		clicks: c.clicks ?? []
	};
});
const refs = await namedReferences();
const outs = run('pkg-00-front-20', { namedReferences: refs.one, namedReferencesTwo: refs.two, items });

// ---- the tests ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const table = [];
const q = (/** @type {any} */ v) => JSON.stringify(v);
const problemsOfModel = [];
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || !r.ready) return void problemsOfModel.push(`${c.name}: ${r.error ?? 'the inputs of mode determination do not fit together'}`);
	const codes = [...new Set(r.codes)];
	if (codes.length > 1) return void problemsOfModel.push(`${c.name}: more than one error: ${codes}`);
	if (r.accepted !== !codes.length) return void problemsOfModel.push(`${c.name}: accepted ${r.accepted} with ${codes}`);
	const lines = [`\tspec: ${q(c.spec)}`, `\tdescription: ${q(`${c.what} (${r.mode} mode)`)}`];
	if (c.clicks) {
		if (!r.run || r.run.some((/** @type {any} */ p) => !p.ok)) return void problemsOfModel.push(`${c.name}: the model does not run the component: ${q(r)}`);
		lines.push(`\tkind: 'runtime'`);
		if (c.modes) lines.push(`\tmodes: ${q(c.modes)}`);
		if (Object.keys(c.options).length) lines.push(`\tcompileOptions: ${q(c.options)}`);
		const tags = r.run.some((/** @type {any} */ p) => p.tags.length);
		const logs = r.run.some((/** @type {any} */ p) => p.logs.length);
		/** @type {any[]} */
		let logged = [];
		const phases = r.run.map((/** @type {any} */ p, /** @type {number} */ i) => {
			logged = [...logged, ...p.logs];
			return (
				(i ? `\t\tclick(${c.clicks?.[i - 1]});\n` : '') +
				`\t\tassert.deepEqual(texts(), ${q(p.texts)});\n` +
				(tags ? `\t\tassert.deepEqual(tags(), ${q(p.tags)});\n` : '') +
				(logs ? `\t\tassert.deepEqual(logs, ${q(logged)});\n` : '')
			);
		});
		lines.push(
			`\ttest({ target, assert, flushSync${logs ? ', logs' : ''} }) {\n` +
				`\t\tconst texts = () => [...target.querySelectorAll('${c.name === 'run-select' ? 'option, p' : 'p'}')].map((p) => p.textContent);\n` +
				(tags ? `\t\tconst tags = () => [...target.querySelectorAll('[data-tag]')].map((e) => e.localName);\n` : '') +
				`\t\tconst click = (k) => {\n\t\t\ttarget.querySelectorAll('button')[k].click();\n\t\t\tflushSync();\n\t\t};\n` +
				`${phases.join('')}\t}`
		);
		table.push(`${c.name}: ${r.mode} ${q(r.run.map((/** @type {any} */ p) => [p.texts, p.tags, p.logs]))}`);
	} else {
		const opts = Object.keys(c.options).length ? [`\tcompileOptions: ${q(c.options)}`] : [];
		if (codes.length) lines.push(`\tkind: 'compile-error'`, ...opts, `\terror: { code: ${q(codes[0])} }`);
		else lines.push(`\tkind: 'compile'`, ...opts);
		table.push(`${c.name}: ${r.mode} ${codes[0] ?? 'accepted'}`);
	}
	files.set(`${c.name}/${FILENAME}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/00-front-20.js from the Lean model of legacy components\n` +
			`// (formal/lean/SvelteElements/Pkg00Front20.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});
if (problemsOfModel.length) throw new Error(problemsOfModel.join('\n'));
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

// ---- the files ---------------------------------------------------------------------------------
if (process.argv.includes('--check')) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(table.join('\n'));
}
