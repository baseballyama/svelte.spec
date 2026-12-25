#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-04) for the static semantics of
 * the blocks (sec-if-block-early-errors, sec-each-block-early-errors, sec-each-block-scope,
 * sec-key-block-early-errors, sec-await-block-early-errors, sec-blocks-warnings) from the Lean model
 * (formal/lean/SvelteStatic/Pkg09ControlFlow04*.lean), whose command `svelte-model check-blocks` this
 * script calls. The names of the tests start with the requirement:
 *
 * - `<requirement>--*` with an error: a component that breaks the requirement once, alone;
 * - `<requirement>--accepted*`: the forms that the requirement allows, together in one component;
 * - `block.empty--*` and `each.bind-rest--*`: several fragments or directives in one component,
 *   with the exact list of the warnings.
 *
 * The input is that of `check-unified` (tools/lean-check/unified-run.js): the abstract syntax that the
 * model constructs from its own parse, the oracle answers and the syntax trees. `check-blocks` ignores
 * the answer of the oracle about rest elements (tools/lean-check/codes.js) and decides it on the trees.
 *
 * The script fails if the model reports two error codes for a component, because the specification does
 * not order them; if a case named `accepted` is rejected or warned about, or a case with another name is
 * neither; and if a hypothesis of the theorems that the command evaluates does not hold (`blocks`,
 * `contexts`, `distinct`, `noClassName`).
 *
 * Not generated, because the reference has a known defect (the NOTEs of the clauses): white space of more
 * than a few characters before `:then` and `:catch`, a destructuring assignment to an each item, and an
 * assignment in a default value of a context, `{:then}` or `{:catch}` pattern
 * (sec-annex-f-block-pattern-unchecked).
 *
 *   node tools/lean-packages/09-control-flow-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { a11yExtras } from '../lean-check/a11y.js';
import { sideTable, declarations, parenIgnores } from '../lean-check/unified.js';
import { run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-09-control-flow-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const RUNES = { runes: true };
const LEGACY = { runes: false };

/** @typedef {{ name: string, req: string[], source: string, options: any, what: string }} Case */
/** @type {Case[]} */
const cases = [];

const SETUP = "let x = 1, v = 1, w = 2;\nlet list = [{ a: 1, b: [1, 2, 3] }];\nlet p = Promise.resolve(1);";
const STATE = "let x = $state(1), v = $state(1), w = $state(2);\nlet list = $state([{ a: 1, b: [1, 2, 3] }]);\nlet p = Promise.resolve(1);";

/**
 * @param {string | string[]} req the requirement, or several, the first one for the name
 * @param {string} name @param {string} markup @param {string} what @param {any} options
 * @param {{ ts?: boolean }} [o]
 */
function add(req, name, markup, what, options, { ts } = {}) {
	const reqs = [req].flat();
	const body = (markup.includes('<Child') ? "import Child from './Child.svelte';\n" : '') + (options.runes ? STATE : SETUP);
	cases.push({
		name: `${reqs[0]}--${name}`,
		req: reqs,
		source: `<script${ts ? ' lang="ts"' : ''}>\n${body.replace(/^/gm, '\t')}\n</script>\n\n${markup}\n`,
		options,
		what
	});
}

// ---- white space after `{` -----------------------------------------------------------------------
const WS = ['if.opening-whitespace', 'each.opening-whitespace', 'key.opening-whitespace', 'await.opening-whitespace'];
add(WS[0], 'open', '{ #if v}a{/if}', 'a space before `#if` in runes mode', RUNES);
add(WS[0], 'else-if', '{#if v}a{:else if w}b{\n\t:else if x}c{/if}', 'a line break and a tab before the second `:else if` in runes mode', RUNES);
add(WS[1], 'open', '{\t#each list as item}{item.a}{/each}', 'a tab before `#each` in runes mode', RUNES);
add(WS[1], 'open-legacy', '{ #each list as item}{item.a}{/each}', 'a space before `#each` in legacy mode', LEGACY);
add(WS[2], 'open', '{\u00A0#key v}a{/key}', 'a no-break space before `#key` in runes mode', RUNES);
add(WS[3], 'open', '{ #await p}a{:then}b{/await}', 'a space before `#await` in runes mode', RUNES);
add(WS[3], 'open-then', '{\n#await p then r}{r}{/await}', 'a line break before `#await` of a block with `then` in its opening tag, in runes mode', RUNES);
add(WS[3], 'then', '{#await p}a{ :then r}{r}{/await}', 'a space before `:then` with a pattern in runes mode', RUNES);
add(WS[3], 'catch', '{#await p}a{:then r}{r}{\t:catch { message }}{message}{/await}', 'a tab before `:catch` with a pattern in runes mode', RUNES);
const CLOSED = '{#if v}a{:else if w}b{ :else}c{ /if}\n{#each list as item}{item.a}{\n:else}b{\t/each}\n{#key v}a{ /key}\n{#await p}a{ :then}b{ :catch}c{ /await}\n{#await p then r}{r}{ /await}';
add(WS, 'accepted', CLOSED, 'white space in `{:else}`, in clauses of an await block without a pattern and in closing tags, in runes mode', RUNES);
add(
	[WS[0], WS[2], WS[3]],
	'accepted-legacy',
	`${CLOSED}\n{ #if v}a{\n:else if w}b{/if}\n{ #key v}a{/key}\n{ #await p}a{ :then r}{r}{ :catch e}{e}{/await}`,
	'white space in every tag of if, key and await blocks, in legacy mode',
	LEGACY
);

// ---- block.empty ---------------------------------------------------------------------------------
const EMPTY =
	'{#if v} {:else if w}\n{:else}\t{/if}\n{#each list as item}\u00A0{:else}\uFEFF{/each}\n{#key v} \n {/key}\n{#await p}\u2003{:then}\u2028{:catch} {/await}\n{#snippet s()} {/snippet}';
add('block.empty', 'clauses', EMPTY, 'white space alone, in different forms, in the nine kinds of clause fragments', RUNES);
add('block.empty', 'nested', '<div>{#if v}{#each list as item}<p>{#key v} {/key}</p>{/each}{/if}</div>', 'white space alone in a block that is nested in elements and blocks, in legacy mode', LEGACY);
add(
	'block.empty',
	'accepted',
	'{#if v}{:else if w}<!-- c -->{:else} <!-- c --> {/if}\n{#each list as item}&#32;{:else}&nbsp;{/each}\n{#key v} {v} {/key}\n{#await p}\u0085{:then}{/await}\n{#await p then} a {/await}\n<div> </div>\n{#if v}<p> </p>{/if}',
	'no node, comments, character references, other nodes, and white space in elements',
	RUNES
);
add(
	'block.empty',
	'ignored',
	'<!-- svelte-ignore block_empty -->\n{#if v} {/if}\n<!-- svelte-ignore block_empty -->\n<!-- c -->\n<div>{#if v}{#key v} {/key}{/if}</div>\n{#key v}\n\t<!-- svelte-ignore block_empty -->\n\t{#if v} {/if}\n\t{#if w} {/if}\n{/key}\n<!-- svelte-ignore a11y_missing_attribute -->\n{#key v} {/key}',
	'`svelte-ignore` comments of the block and of a node around it, and two blocks that no such comment covers',
	RUNES
);

// ---- each.key-without-as -------------------------------------------------------------------------
add('each.key-without-as', 'index', '{#each list, i (v)}{i}{/each}', 'a key and an index without a context', RUNES);
add('each.key-without-as', 'expression', '{#each list, i (i + 1)}{i}{/each}', 'a key that contains the index, in legacy mode', LEGACY);
add('each.key-without-as', 'literal', '<div>{#if v}{#each list, i (1)}{i}{/each}{/if}</div>', 'a literal as the key, in nested fragments', RUNES);
add('each.key-without-as', 'accepted-ts', '{#each list, i (i as number)}{i}{/each}\n{#each list, i ((i)!)}{i}{/each}', 'a key that is the index inside TypeScript syntax, which is erased', RUNES, { ts: true });
add('each.key-without-as', 'other-name', '{#each list, i (x)}{i}{/each}', 'a key that is a variable with another name than the index, in legacy mode', LEGACY);
add('each.key-without-as', 'accepted', '{#each list, i (i)}{i}{/each}\n{#each list, i ((i))}{i}{/each}\n{#each list as item, i (i)}{i}{/each}\n{#each list as item (item)}a{/each}\n{#each list}a{/each}', 'a key that is exactly the index, keys with a context, and no key', RUNES);

// ---- each.context-rune-name ----------------------------------------------------------------------
add('each.context-rune-name', 'state', '{#each [1] as $state}a{/each}', 'a context named `$state` in legacy mode', LEGACY);
add('each.context-rune-name', 'derived', '{#if v}{#each [1] as $derived, i (i)}a{/each}{/if}', 'a context named `$derived` in a nested block in runes mode', RUNES);
add('each.context-rune-name', 'typed', '{#each [1] as $state: number}a{/each}', 'a context named `$state` with a type annotation', RUNES, { ts: true });
add('each.context-rune-name', 'accepted', '{#each [1] as $effect}a{/each}\n{#each [{}] as { $state }}a{/each}\n{#each [[1]] as [$derived]}a{/each}\n{#each [1] as state, derived}{state}{derived}{/each}', 'another rune name, and the names in a pattern', LEGACY);

// ---- each.scope and each.index-binding -----------------------------------------------------------
const SCOPE = ['each.scope', 'each.index-binding'];
add(SCOPE, 'key', '{#each list as item, x (x = 1)}{item.a}{/each}', 'an assignment in the key to the index, which hides a variable of the script', RUNES);
add(SCOPE, 'body', '{#each list as item, x}{#if v}<div>{#key v}<button onclick={() => (x = 1)}>a</button>{/key}</div>{/if}{/each}', 'an assignment to the index in nested fragments of the body', RUNES);
add(
	SCOPE,
	'accepted',
	'{#each (x = 1, list) as item, x}{x}{:else}<button onclick={() => (x = 2)}>a</button>{/each}\n<button onclick={() => x++}>b</button>\n{#each list as x}{#snippet s()}<button onclick={() => x.a++}>c</button>{/snippet}{/each}\n{#each list as item, x}<button onclick={(x) => { x = 1; }}>d</button>{/each}',
	'assignments to the variable of the script in the collection, in the else fragment and after the block, and one to a parameter that hides the index',
	RUNES
);
add(SCOPE, 'accepted-hidden', '{#each list as item, x}{#each item.b as x}<button onclick={() => (x = 1)}>a</button><Child bind:x />{/each}{/each}', 'an each item in legacy mode that hides the index of an outer block', LEGACY);
add('each.index-binding', 'update-legacy', '{#each list as item, i}<button onclick={() => i++}>a</button>{/each}', 'an update of the index in legacy mode', LEGACY);
add('each.index-binding', 'destructuring', '{#each list as item, i}<button onclick={() => ([{ a: i }] = [{ a: 1 }])}>a</button>{/each}', 'a destructuring assignment to the index in runes mode', RUNES);
add('each.index-binding', 'destructuring-legacy', '{#each list as item, i}<button onclick={() => ({ i } = { i: 1 })}>a</button>{/each}', 'a destructuring assignment to the index in legacy mode', LEGACY);
add('each.index-binding', 'bind', '{#each list as item, i (item)}<Child bind:x={i} />{/each}', 'a bind directive with the index in runes mode', RUNES);
add('each.index-binding', 'bind-legacy', '{#each list, i}<p bind:this={i}></p>{/each}', '`bind:this` with the index of a block without a context, in legacy mode', LEGACY);

// ---- each.context-bindings -----------------------------------------------------------------------
const ITEM = 'each.context-bindings';
add(ITEM, 'assignment', '{#each list as item}<button onclick={() => (item = 1)}>a</button>{/each}', 'an assignment to the context', RUNES);
add(ITEM, 'update', '{#each list as { b: [, n] }}{#if v}<button onclick={() => n++}>a</button>{/if}{/each}', 'an update of a name in a nested pattern, in a nested block', RUNES);
add(ITEM, 'bind', '{#each list as { a = 1 }}<Child bind:x={a} />{/each}', 'a bind directive with a name that has a default value', RUNES);
add(ITEM, 'bind-this', '{#each list as item}<p bind:this={item}></p>{/each}', '`bind:this` with the context', RUNES);
add(ITEM, 'bind-rest', '{#each list as { a, ...rest }}<Child bind:rest />{a}{/each}', 'a shorthand bind directive with a rest name', RUNES);
add([ITEM, SCOPE[0]], 'key', '{#each list as x (x = 1)}a{/each}', 'an assignment to the context in the key', RUNES);
add(
	[ITEM, SCOPE[0]],
	'accepted',
	'{#each list as item}<button onclick={() => (item.a = 1)}>a</button><button onclick={() => item.b[0]++}>b</button><Child bind:x={item.a} /><p bind:this={item.c}></p>{/each}\n{#each (x = 1, list) as x}{x.a}{:else}<Child bind:x />{/each}\n<Child bind:x />',
	'assignments and bindings to members of the context, and to a variable with its name outside the scope of the block',
	RUNES
);
add(ITEM, 'accepted-legacy', '{#each list as item}<button onclick={() => (item = 1)}>a</button><Child bind:x={item} />{/each}\n{#each list as { a, b: [c] }}<button onclick={() => a++}>b</button><Child bind:c />{/each}', 'assignments and bindings to names of the context in legacy mode', LEGACY);

// ---- await.value-binding -------------------------------------------------------------------------
const VALUE = 'await.value-binding';
add(VALUE, 'then', '{#await p then r}<button onclick={() => (r = 1)}>a</button>{/await}', 'an assignment to the value in runes mode', RUNES);
add(VALUE, 'then-bind', '{#await p}a{:then { a: [r] }}{#if v}<Child bind:x={r} />{/if}{/await}', 'a bind directive with a name in the pattern of the value, in a nested block in legacy mode', LEGACY);
add(VALUE, 'catch', '{#await p}a{:catch { message }}<button onclick={() => message++}>a</button>{/await}', 'an update of a name in the pattern of the error in legacy mode', LEGACY);
add(VALUE, 'catch-bind', '{#await p catch x}<p bind:this={x}></p>{/await}', '`bind:this` with the error, which hides a variable of the script, in runes mode', RUNES);
add(VALUE, 'then-destructuring', '{#await p then [r]}<button onclick={() => ([r] = [1])}>a</button>{/await}', 'a destructuring assignment to a name in the pattern of the value, in legacy mode', LEGACY);
add(VALUE, 'catch-destructuring', '{#await p catch e}<button onclick={() => ({ a: { e } } = { a: { e: 1 } })}>a</button>{/await}', 'a destructuring assignment to the error, in runes mode', RUNES);
add(
	VALUE,
	'accepted',
	'{#await (x = 2, p)}<Child bind:x />{:then x}<button onclick={() => (x.a = 1)}>a</button><Child bind:x={x.b} />{:catch e}<button onclick={() => (x = 1)}>b</button>{e}{/await}\n{#await p}a{:then r}{r}{:catch x}{x}{/await}\n<Child bind:x />',
	'a variable of the script with the name of the value, in the expression of the block, in the pending and the catch fragment and after the block, and members of the value',
	RUNES
);

// ---- each.bind-rest ------------------------------------------------------------------------------
const REST = 'each.bind-rest';
const RESTS =
	'{#each list as { a, ...rest }}<Child bind:x={rest} /><Child bind:x={rest.b} /><Child bind:x={a} />{/each}\n' +
	'{#each [[1, 2, [3]]] as [first, ...[second, third]]}<Child bind:x={third[0].c} /><Child bind:x={first.c} />{#each [1] as n}{#if n}<Child bind:second />{/if}{/each}{/each}\n' +
	'{#each [{ a: [1] }] as { a: [...{ length }] = [] }}<Child bind:length />{/each}';
add(REST, 'legacy', RESTS, 'identifiers and members of names inside rest elements, and of other names, in legacy mode', LEGACY);
add(REST, 'runes', RESTS.replace('<Child bind:x={rest} />', '').replace('<Child bind:x={a} />', '').replace('<Child bind:second />', '<p bind:this={second.d}></p>').replace('<Child bind:length />', '<Child bind:x={(length).a.b} />'), 'members of names inside rest elements in runes mode', RUNES);
add(REST, 'this', '{#each list as { a, ...rest }}<p bind:this={rest}></p><p bind:this={rest.b[0].c}></p><p bind:this={a}></p>{/each}', '`bind:this` with a rest name, with a member of it and with another name, in legacy mode', LEGACY);
add(
	REST,
	'accepted',
	'{#each list as { a, ...rest }}{#each rest.b as rest}<Child bind:x={rest} /><Child bind:x={rest.a} />{/each}{#if a}<Child bind:x={list[rest].a} />{/if}{/each}\n{#each list as { b: [, ...rest] }}{rest}<Child bind:x={v} />{/each}\n<!-- svelte-ignore bind_invalid_each_rest -->\n{#each [[1]] as [...rest]}<Child bind:rest />{/each}\n{#each [[1]] as [...rest]}\n\t<!-- svelte-ignore bind_invalid_each_rest -->\n\t<Child bind:x={rest[0]} />\n{/each}',
	'a name that hides the rest name, a rest name in a computed key only, other names, and `svelte-ignore` comments',
	LEGACY
);

// ---- the model -----------------------------------------------------------------------------------

/** @param {any} v @param {any[]} [out] @returns {any[]} */
function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/**
 * The answers for the fragments of the model's abstract syntax: an entry of convert.js for the same
 * expression without the parentheses and white space around it, or for the same pattern without
 * its type annotation, answers for the fragment with them.
 * @param {any} component @param {any[]} entries
 */
function rekey(component, entries) {
	const key = (/** @type {any} */ e) => `${e.kind}:${e.span.start}:${e.span.stop}`;
	const have = new Set(entries.map(key));
	const extra = [];
	for (const f of jsFragments(component)) {
		if (have.has(key(f))) continue;
		const chars = [...f.text];
		const best = entries
			.filter((e) => {
				if (e.kind !== f.kind || e.span.start < f.span.start || e.span.stop > f.span.stop) return false;
				const pre = chars.slice(0, e.span.start - f.span.start).join('');
				const post = chars.slice(e.span.stop - f.span.start).join('');
				return /^[\s(]*$/.test(pre) && (f.kind === 'pattern' ? /^\s*(:|$)/ : /^[\s)]*$/).test(post);
			})
			.sort((a, b) => b.span.stop - b.span.start - (a.span.stop - a.span.start))[0];
		if (best) extra.push({ ...best, span: f.span });
	}
	return [...entries, ...extra];
}

const FILENAME = 'main.svelte';
const convs = cases.map((c) => convert(c.source, c.options));
const items = cases.map((c, k) => {
	const item = astItem(c.source, { fragments: convs[k].syntax.fragments });
	return { ...item, declarations: declarations(c.source, item) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const inputs = cases.map((c, k) => {
	const ast = asts[k];
	if (!ast.ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(ast)}`);
	const base = convs[k];
	const component = ast.component;
	const input = codesInput(
		{
			...base,
			component,
			syntax: { ...base.syntax, fragments: rekey(component, base.syntax.fragments) },
			static: { ...base.static, bound: rekey(component, base.static.bound) }
		},
		c.source,
		c.options,
		{ filename: FILENAME, warnings: [] }
	);
	const ignores = new Map((input.static.ignores ?? []).map((/** @type {any} */ e) => [`${e.span.start}:${e.span.stop}`, e]));
	for (const e of parenIgnores(c.source)) if (!ignores.has(`${e.span.start}:${e.span.stop}`)) ignores.set(`${e.span.start}:${e.span.stop}`, e);
	input.static = { ...input.static, ignores: [...ignores.values()] };
	const { renderer, text } = a11yExtras(input.component, c.options, []);
	return { ...input, es: extInput(input, c.source).es, renderer, text, side: sideTable(c.source) };
});
const outs = run('check-blocks', inputs);

// ---- the tests -----------------------------------------------------------------------------------

const CHILD = `<script>\n\tlet { x = $bindable(), ...rest } = $props();\n</script>\n\n<p>{typeof x} {Object.keys(rest).length}</p>\n`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	if (!r.distinct || !r.noClassName || r.contexts.includes(false) || r.blocks.some((/** @type {any} */ b) => !b.alone || b.openings.includes(null)))
		throw new Error(`${c.name}: a hypothesis of the theorems does not hold: ${JSON.stringify({ ...r, diagnostics: undefined })}`);
	const codes = (/** @type {string} */ s) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code);
	const errors = [...new Set(codes('error'))];
	const warnings = codes('warning').sort();
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const code = errors[0];
	if (c.name.includes('--accepted') !== (!code && !warnings.length)) throw new Error(`${c.name}: ${code ?? JSON.stringify(warnings)}`);
	const kind = code ? 'compile-error' : warnings.length ? 'compile-warning' : 'compile';
	for (const s of code ? [code] : [...new Set(warnings)]) stats[s] = (stats[s] ?? 0) + 1;
	if (kind === 'compile') stats.accepted = (stats.accepted ?? 0) + 1;
	const lines = [
		`\tspec: ${JSON.stringify(c.req)}`,
		`\tdescription: ${JSON.stringify(`${c.what[0].toUpperCase()}${c.what.slice(1)} (generated from the Lean model)`)}`,
		`\tkind: '${kind}'`,
		`\tcompileOptions: ${JSON.stringify(c.options)}`
	];
	if (code) lines.push(`\terror: { code: '${code}' }`);
	else lines.push(`\twarnings: ${JSON.stringify(warnings)}`);
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/09-control-flow-04.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic/Pkg09ControlFlow04.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
if (check) {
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
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
