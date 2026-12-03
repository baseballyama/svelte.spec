#!/usr/bin/env node
// Generates conformance tests from the Lean model of the codes that `check` and `checkAll` did not
// decide (formal/lean/SvelteStatic/RowsConstRef.lean, `svelte-model check-rows`;
// spec/93-annex-d-formal/05-static.md, sec-annex-d-static-rows).
//
//   node tools/gen-lean-static-rows-tests.js [--out DIR] [--clean] [--dry]
//
// Family `const-ref-*`: const_tag_invalid_reference (snippet.props.const-reference-async). The
// cases combine the element whose content declares (a component, `svelte:boundary` with a
// `failed`, `pending` or other snippet), the declaration (a const tag, a `const` or `let`
// declaration tag), the place of the reference in the snippet (directly, inside an element, inside
// an if block, shadowed by a parameter, a local const tag of the snippet, inside a snippet of a
// nested component), and the `experimental.async` option. A snippet nested in an element or in a
// block of the content (not a snippet prop), and snippet props of `svelte:component` and
// `svelte:self`, are also generated.
//
// Not generated: a reference from a snippet prop of a component nested inside the body of a
// constrained snippet, with `experimental.async`. snippet.props.const-reference-async exempts
// "snippets nested deeper (inside ... another component ...) in the content" and does not say
// whether that covers a component inside the body of a snippet prop; the model rejects the
// reference, svelte accepts it (and then throws at run time). Until the requirement is settled
// such a test would assert one reading of it (sec-annex-d-static-rows-tests).
//
// The model decides each component with `check-rows` (abstract syntax and JavaScript facts of
// tools/lean-check/convert.js). One error code gives a `compile-error` test with
// that code; more than one error code is left out; otherwise the test is a `compile` test (without a
// warning list: `check` decides only some warnings). Each case cites the requirements of its
// outcome.

import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from './lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const EXE = path.join(LEAN, '.lake/build/bin/svelte-model');
const SUITE = path.join(ROOT, 'tests/suite');
const DIR = '90-formal-static-rows';
const args = process.argv.slice(2);
const opt = (n, d) => (args.includes(`--${n}`) ? args[args.indexOf(`--${n}`) + 1] : d);
const out = path.resolve(opt('out', path.join(SUITE, DIR)));
const clean = args.includes('--clean');
const dry = args.includes('--dry');

/** @type {{ name: string, source: string, files?: Record<string, string>, co: object, spec: string[], description: string }[]} */
const cases = [];

// ---- const_tag_invalid_reference -----------------------------------------------------------------
const CHILD = { 'Child.svelte': '<p>child</p>\n' };
const CONTAINERS = [
	{ k: 'component', open: '<Child>', close: '</Child>', snippet: 'prop', script: true, d: 'a snippet prop of a component', constrained: true },
	{ k: 'boundary-failed', open: '<svelte:boundary>', close: '</svelte:boundary>', snippet: 'failed', d: 'the failed snippet of svelte:boundary', constrained: true },
	{ k: 'boundary-pending', open: '<svelte:boundary>', close: '</svelte:boundary>', snippet: 'pending', d: 'the pending snippet of svelte:boundary', constrained: true },
	{ k: 'boundary-other', open: '<svelte:boundary>', close: '</svelte:boundary>', snippet: 'other', d: 'a snippet named other in svelte:boundary', constrained: false }
];
const DECLS = [
	{ k: 'const-tag', src: '{@const x = 1}', d: 'a const tag' },
	{ k: 'decl-const', src: '{const x = 1}', d: 'a const declaration tag' },
	{ k: 'decl-let', src: '{let x = 1}', d: 'a let declaration tag' }
];
const PLACES = [
	{ k: 'direct', params: '', body: '{x}', d: 'directly in its body', refers: true },
	{ k: 'element', params: '', body: '<span>{x}</span>', d: 'inside an element of its body', refers: true },
	{ k: 'if', params: '', body: '{#if true}{x}{/if}', d: 'inside an if block of its body', refers: true },
	{ k: 'param', params: 'x', body: '{x}', d: 'that resolves to a parameter of the snippet', refers: false },
	{ k: 'local', params: '', body: '{@const x = 2}{x}', d: 'that resolves to a const tag of the snippet itself', refers: false },
	{ k: 'nested-component', params: '', body: '<Child>{#snippet t()}{x}{/snippet}</Child>', d: 'inside a snippet prop of a component nested in its body', refers: true, needsChild: true }
];
for (const ctr of CONTAINERS) {
	for (const dcl of DECLS) {
		for (const p of PLACES) {
			for (const async of [true, false]) {
				const script = ctr.script || p.needsChild ? "<script>\n\timport Child from './Child.svelte';\n</script>\n\n" : '';
				const source = `${script}${ctr.open}\n\t${dcl.src}\n\t{x}\n\t{#snippet ${ctr.snippet}(${p.params})}${p.body}{/snippet}\n${ctr.close}\n`;
				const violates = ctr.constrained && p.refers;
				// the contested reading (see the header): not generated
				if (async && ctr.constrained && p.k === 'nested-component') continue;
				// a parameter or a local const tag of the snippet shadows the binding of the content:
				// the reference never denotes it (ResolveBinding); with `experimental.async` the rule
				// allows declarations inside the snippet itself
				const shadow = ['scope.snippet', 'scope.shadowing', 'scope.resolution'];
				const spec = !p.refers
					? async && ctr.constrained
						? ['snippet.props.const-reference-async', ...shadow]
						: shadow
					: async
						? ['snippet.props.const-reference-async']
						: ctr.k === 'component'
							? ['snippet.props.const-reference']
							: ctr.constrained
								? ['snippet.props.boundary-const-reference']
								: ['snippet.scope.closure', 'scope.fragment'];
				cases.push({
					name: `const-ref-${ctr.k}-${dcl.k}-${p.k}-${async ? 'async' : 'sync'}`,
					source,
					files: ctr.script || p.needsChild ? CHILD : undefined,
					co: { runes: true, experimental: { async } },
					spec,
					description: `a reference to ${dcl.d} of the content from ${ctr.d}, ${p.d}, ${async ? 'with' : 'without'} experimental.async${violates && async ? ' (rejected)' : ''}`
				});
			}
		}
	}
}
// a snippet block nested in an element of the implicit children content is not a snippet prop
for (const async of [true, false]) {
	cases.push({
		name: `const-ref-component-nested-element-${async ? 'async' : 'sync'}`,
		source: "<script>\n\timport Child from './Child.svelte';\n</script>\n\n<Child>\n\t{@const x = 1}\n\t<div>\n\t\t{#snippet s()}{x}{/snippet}\n\t\t{@render s()}\n\t</div>\n</Child>\n",
		files: CHILD,
		co: { runes: true, experimental: { async } },
		spec: ['snippet.props.const-reference-async'],
		description: `a reference to a const tag of the content from a snippet nested in an element of the content (not a snippet prop), ${async ? 'with' : 'without'} experimental.async`
	});
}

// a snippet block nested in a block of the implicit children content is not a snippet prop
for (const async of [true, false]) {
	cases.push({
		name: `const-ref-component-nested-block-${async ? 'async' : 'sync'}`,
		source: "<script>\n\timport Child from './Child.svelte';\n</script>\n\n<Child>\n\t{@const x = 1}\n\t{#if true}\n\t\t{#snippet s()}{x}{/snippet}\n\t\t{@render s()}\n\t{/if}\n</Child>\n",
		files: CHILD,
		co: { runes: true, experimental: { async } },
		spec: async ? ['snippet.props.const-reference-async'] : ['snippet.scope.closure', 'scope.fragment'],
		description: `a reference to a const tag of the content from a snippet nested in an if block of the content (not a snippet prop), ${async ? 'with' : 'without'} experimental.async`
	});
}
// snippet props of the other component elements: `svelte:component` and `svelte:self`
// (sec-snippets-children-content: a component element)
const OTHER_COMPONENTS = [
	{
		k: 'svelte-component',
		script: "<script>\n\timport Child from './Child.svelte';\n</script>\n\n",
		open: '<svelte:component this={Child}>',
		close: '</svelte:component>',
		decl: { k: 'const-tag', src: '{@const x = 1}', d: 'a const tag' },
		d: 'a snippet prop of a svelte:component element'
	},
	{
		k: 'svelte-self',
		script: '',
		open: '{#if false}\n<svelte:self>',
		close: '</svelte:self>\n{/if}',
		// a const tag may not be a direct child of svelte:self (const.placement)
		decl: { k: 'decl-const', src: '{const x = 1}', d: 'a const declaration tag' },
		d: 'a snippet prop of a svelte:self element (inside an if block)'
	}
];
for (const oc of OTHER_COMPONENTS) {
	for (const async of [true, false]) {
		cases.push({
			name: `const-ref-${oc.k}-${oc.decl.k}-direct-${async ? 'async' : 'sync'}`,
			source: `${oc.script}${oc.open}\n\t${oc.decl.src}\n\t{x}\n\t{#snippet prop()}{x}{/snippet}\n${oc.close}\n`,
			files: oc.script ? CHILD : undefined,
			co: { runes: true, experimental: { async } },
			spec: async ? ['snippet.props.const-reference-async'] : ['snippet.props.const-reference'],
			description: `a reference to ${oc.decl.d} of the content from ${oc.d}, directly in its body, ${async ? 'with experimental.async (rejected)' : 'without experimental.async'}`
		});
	}
}

// ---- decide and write ----------------------------------------------------------------------------
const known = new Set();
const walkSpec = (d) => {
	for (const e of fs.readdirSync(d, { withFileTypes: true })) {
		const p = path.join(d, e.name);
		if (e.isDirectory()) walkSpec(p);
		else if (e.name.endsWith('.md')) for (const m of fs.readFileSync(p, 'utf8').matchAll(/\[\[req:([^\]]+)\]\]/g)) known.add(m[1]);
	}
};
walkSpec(path.join(ROOT, 'spec'));
for (const c of cases) for (const id of c.spec) if (!known.has(id)) throw new Error(`${c.name}: unknown requirement id ${id}`);

const run = (cmd, items) => {
	if (!items.length) return [];
	const res = spawnSync(EXE, [cmd], { cwd: LEAN, input: JSON.stringify(items), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`svelte-model ${cmd} failed: ${res.stdout?.slice(0, 2000)} ${res.stderr?.slice(0, 2000)}`);
	return JSON.parse(res.stdout);
};
// the abstract syntax and the JavaScript facts of the reference parser (tools/lean-check/convert.js,
// the front end `--front svelte` of tools/lean-check-diff.js), whose fragments are those of the tables
const inputs = cases.map((c) => convert(c.source, c.co));
const results = run('check-rows', inputs);

const files = [];
const stats = { 'compile-error': 0, compile: 0, 'more than one error code': 0 };
cases.forEach((c, i) => {
	const r = results[i];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const errs = [...new Set(r.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code))];
	if (errs.length > 1) {
		stats['more than one error code']++;
		return;
	}
	const kind = errs.length ? 'compile-error' : 'compile';
	stats[kind]++;
	const test = [
		'// Generated by tools/gen-lean-static-rows-tests.js from the Lean model of const_tag_invalid_reference',
		'// (formal/lean/SvelteStatic/RowsConstRef.lean, Annex D, `check-rows`). Do not edit: regenerate.',
		"import { defineTest } from '#harness';",
		'',
		'export default defineTest({',
		`\tspec: ${JSON.stringify(c.spec)},`,
		`\tdescription: ${JSON.stringify(c.description + ' (generated from the Lean model)')},`,
		`\tkind: '${kind}',`,
		`\tcompileOptions: ${JSON.stringify(c.co)},`,
		...(errs.length ? [`\terror: { code: ${JSON.stringify(errs[0])} }`] : []),
		'});',
		''
	].join('\n');
	files.push([c.name, c.source, c.files ?? {}, test]);
});
console.log(`${cases.length} cases: ${Object.entries(stats).map(([k, v]) => `${v} ${k}`).join(', ')}; ${files.length} tests`);
if (dry) process.exit(0);
if (clean) fs.rmSync(out, { recursive: true, force: true });
for (const [name, source, extra, test] of files) {
	const dir = path.join(out, name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), source);
	for (const [f, s] of Object.entries(extra)) fs.writeFileSync(path.join(dir, f), s);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
}
