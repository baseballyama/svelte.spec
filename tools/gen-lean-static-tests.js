#!/usr/bin/env node
// Generates conformance tests from the Lean model of the static semantics (SvelteStatic,
// spec/93-annex-d-formal/05-static.md, sec-annex-d-static-tests).
//
//   node tools/gen-lean-static-tests.js [--out DIR] [--clean] [--dry]
//
// Each family below enumerates small components that combine the parts of a rule (the forms of
// declarations, the kinds of start tag items, the places of a class expression, the options of
// `<svelte:options>`, ...). The model decides each one with `check` (sec-annex-d-static-model):
// the abstract syntax comes from convert.js (`svelte/compiler` `parse`), or, when the reference
// parser rejects the source text, from the Lean parser (`svelte-model ast`, SvelteSyntax), with
// the JavaScript facts of a twin source text of the same length that the reference parser accepts
// (`twin`, for duplicate attributes), or with none. The test is:
//
// * `compile-error` with the code, when the model reports errors of exactly one code;
// * `compile-warning` with the warnings, when the family's warnings are decided by the model and
//   it reports warnings and no error;
// * `compile`, when it reports nothing.
//
// A component for which the model reports errors of several codes is not emitted (the
// specification does not order early errors, so the code of such a test would not be determined).
// Each test cites the requirements that decide its own outcome: the `spec` of a case is a list, or
// a function of the model's result (its error codes, warnings, diagnostics with spans, and mode).
// A `compile` test of a family whose warnings the model decides (`warnings: true`) also states
// that there are no warnings. The model runs through
// `lake env lean --run tools/lean-check/run.lean`, or, with `--exe`, as
// `formal/lean/.lake/build/bin/svelte-model check`.

import fs from 'node:fs';
import path from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from './lean-check/convert.js';
import { astItem, runAst, astCommand } from './lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const args = process.argv.slice(2);
const opt = (n, d) => (args.includes(`--${n}`) ? args[args.indexOf(`--${n}`) + 1] : d);
const out = path.resolve(opt('out', path.join(ROOT, 'tests/suite/90-formal-static')));
const clean = args.includes('--clean');
const dry = args.includes('--dry');

/** @type {Array<{ name: string, source: string, options?: any, spec: string[] | ((r: any) => string[]), description: string, warnings?: boolean }>} */
const cases = [];
const add = (family, i, c) => cases.push({ ...c, name: `${family}-${String(i).padStart(3, '0')}` });

// ---- scope.duplicate in function bodies --------------------------------------------------------
{
	const decl = {
		function: (n) => `function ${n}() {}`,
		var: (n) => `var ${n} = 1;`,
		class: (n) => `class ${n} {}`
	};
	const wraps = [
		['a function declaration', (body) => `function f(x) {\n\t\t${body}\n\t\treturn x;\n\t}`],
		['an arrow function', (body) => `const f = (x) => {\n\t\t${body}\n\t\treturn x;\n\t};`],
		['a method', (body) => `const o = {\n\t\tm(x) {\n\t\t\t${body}\n\t\t\treturn x;\n\t\t}\n\t};`],
		['a nested function', (body) => `function f() {\n\t\treturn function g(x) {\n\t\t\t${body}\n\t\t\treturn x;\n\t\t};\n\t}`]
	];
	let i = 0;
	for (const [wname, wrap] of wraps) {
		for (const a of Object.keys(decl)) {
			for (const b of Object.keys(decl)) {
				// two lexical declarations of one name are ECMA-262 early errors (js_parse_error)
				if ((a === 'class' || b === 'class') && !(a === 'var' || b === 'var')) continue;
				if (a === 'class' && b === 'var') continue;
				if (a === 'var' && b === 'class') continue;
				for (const name of ['y', 'x']) {
					const body = `${decl[a](name)}\n\t\t${decl[b](name)}`;
					add('fn-duplicate', i++, {
						source: `<script>\n\t${wrap(body)}\n</script>\n\n<p>ok</p>\n`,
						spec: ['scope.duplicate'],
						description: `A ${a} and a ${b} declaration of ${name === 'x' ? 'the name of a parameter' : 'one name'} in the body of ${wname}`
					});
				}
			}
		}
	}
}

// ---- scope.dollar.class-expression ------------------------------------------------------------
{
	const places = [
		['the instance script', (cls, decl) => `<script>\n\t${decl}\n\tconst c = ${cls};\n</script>\n\n<p>{typeof c}</p>\n`],
		['the module script', (cls, decl) => `<script module>\n\t${decl}\n\texport const c = ${cls};\n</script>\n\n<p>{typeof c}</p>\n`],
		['a function of the instance script', (cls, decl) => `<script>\n\t${decl}\n\tfunction make() {\n\t\treturn ${cls};\n\t}\n</script>\n\n<p>{typeof make}</p>\n`],
		['a function with a local binding of the name', (cls, decl) => `<script>\n\t${decl}\n\tfunction make() {\n\t\tlet $$NAME = 1;\n\t\treturn [${cls}, $$NAME];\n\t}\n</script>\n\n<p>{typeof make}</p>\n`],
		['an expression of the template', (cls, decl) => `<script>\n\t${decl}\n</script>\n\n<p>{typeof (${cls})}</p>\n`]
	];
	// `$state` is a rune name: the code is the one a reference `$state` there would get, in the
	// component with that reference (whose mode it can determine, sec-annex-d-static-model)
	const names = ['$C', '$foo', '$$foo', '$', 'C', '$state'];
	const decls = [
		['no declaration', () => ''],
		['a declaration of the name without $', (n) => (n.length > 1 && !n.startsWith('$$') ? `let ${n.slice(1)} = 1;` : '')],
		['a rune call', () => 'let r = $state(0);']
	];
	let i = 0;
	for (const [pname, place] of places) {
		for (const n of names) {
			for (const [dname, decl] of decls) {
				const d = decl(n);
				if (dname !== 'no declaration' && d === '') continue;
				const src = place(`class ${n} {}`, d).replaceAll('$$NAME', n.replaceAll('$', '$$$$'));
				const at = src.indexOf(`class ${n} {}`) + 6;
				const local = pname.includes('local binding') ? src.indexOf(`let ${n} = 1;`) + 4 : -1;
				add('class-name', i++, {
					source: src,
					// the requirement of each error by its position: the class name
					// (scope.dollar.class-expression), or the local declaration of the same name
					// (CheckDeclaredName in runes mode, scope.dollar.runes-declarations)
					spec: (r) => {
						const ids = new Set();
						for (const d of r.diagnostics.filter((d) => d.severity === 'error')) {
							if (d.span.start === at) ids.add('scope.dollar.class-expression');
							else if (d.span.start === local) ids.add('scope.dollar.runes-declarations');
							else ids.add('?');
						}
						if (!r.errors.length) {
							ids.add('scope.dollar.class-expression');
							if (local >= 0 && n.startsWith('$')) ids.add('scope.dollar.unchecked');
						}
						return [...ids];
					},
					description: `A class expression named ${n} in ${pname}, with ${dname}`
				});
			}
		}
	}
}

// ---- attr.duplicate, bind.early.duplicate, style.duplicate, component.attr.duplicate ----------
{
	const items = {
		attr: (n) => `${n}="1"`,
		bind: (n) => `bind:${n}={v}`,
		class: (n) => `class:${n}`,
		style: (n) => `style:${n}="red"`,
		on: (n) => `on:${n}={f}`,
		spread: () => '{...rest}'
	};
	const elems = [
		['a regular element', (attrs) => `<input ${attrs} />`],
		['a component', (attrs) => `<Child ${attrs} />`],
		['svelte:element', (attrs) => `<svelte:element this="div" ${attrs}></svelte:element>`]
	];
	let i = 0;
	const kinds = Object.keys(items);
	for (const [ename, elem] of elems) {
		for (let a = 0; a < kinds.length; a++) {
			for (let b = a; b < kinds.length; b++) {
				const ka = kinds[a];
				const kb = kinds[b];
				if (ka === 'spread' && kb === 'spread') continue;
				if (ename === 'a component' && (ka === 'class' || kb === 'class' || ka === 'style' || kb === 'style')) continue;
				for (const sep of [false, true]) {
					if (sep && ename !== 'a component') continue;
					const name = 'value';
					const attrs = [items[ka](name), ...(sep ? ['{...rest}'] : []), items[kb](name)].join(' ');
					// the same component with the second name changed (same length): the reference parser
					// rejects a duplicate attribute, so the JavaScript facts come from this twin
					const twinAttrs = [items[ka](name), ...(sep ? ['{...rest}'] : []), items[kb]('valuf')].join(' ');
					const script = `<script>\n\timport Child from './Child.svelte';\n\tlet v = $state('');\n\tlet rest = {};\n\tfunction f() {}\n</script>\n\n`;
					const ids = [ename === 'a component' ? 'component.attr.duplicate' : 'attr.duplicate'];
					if ((ka === 'bind' && (kb === 'bind' || kb === 'attr')) || (kb === 'bind' && ka === 'attr')) ids.push('bind.early.duplicate');
					if (ka === 'style' && kb === 'style') ids.push('style.duplicate');
					add('attr-duplicate', i++, {
						source: script + elem(attrs) + '\n',
						twin: script + elem(twinAttrs) + '\n',
						files: { 'Child.svelte': '<script>\n\tlet { value = $bindable() } = $props();\n</script>\n' },
						spec: ids,
						description: `${ename} with ${ka} and ${kb} items of the same name${sep ? ', separated by a spread attribute' : ''}`
					});
				}
			}
		}
	}
	// the top-level script and style elements
	for (const [what, src] of [
		['two lang attributes on the instance script', '<script lang="ts" lang="ts">\n\tlet x = 1;\n</script>\n\n<p>{x}</p>\n'],
		['two module attributes on a script', '<script module module>\n\texport const x = 1;\n</script>\n\n<p>{x}</p>\n'],
		['a module and a lang attribute on a script', '<script module lang="ts">\n\texport const x = 1;\n</script>\n\n<p>{x}</p>\n'],
		['two lang attributes on the style element', '<p>x</p>\n\n<style lang="css" lang="css">\n\tp {\n\t\tcolor: red;\n\t}\n</style>\n']
	])
		add('attr-duplicate', i++, { source: src, spec: ['source.static-attribute.duplicate'], description: `A component with ${what}` });
}

// ---- <svelte:options> ------------------------------------------------------------------------
{
	const attrs = [
		'runes', 'runes={true}', 'runes={false}', 'runes="true"', 'runes={1}', 'runes={null}',
		'immutable', 'immutable={false}', 'immutable="no"', 'accessors={true}', 'accessors={0}',
		'preserveWhitespace', 'preserveWhitespace="x"',
		'namespace="svg"', 'namespace="html"', 'namespace="mathml"', 'namespace="http://www.w3.org/2000/svg"',
		'namespace="xml"', 'namespace={"svg"}', 'namespace={1}', 'namespace',
		'css="injected"', 'css="external"', 'css={"injected"}', 'css',
		'tag="my-el"', 'foo', 'Runes', 'on:click={f}', '{...o}', 'bind:value={v}'
	];
	const reqOf = (a) => {
		if (/^(on:|bind:|\{)/.test(a)) return 'options.element.attribute-kind';
		const name = a.split('=')[0];
		if (name === 'tag') return 'options.element.tag';
		if (['runes', 'immutable', 'accessors', 'preserveWhitespace'].includes(name)) return 'options.element.boolean';
		if (name === 'namespace') return 'options.element.namespace-value';
		if (name === 'css') return 'options.element.css-value';
		return 'options.element.unknown-attribute';
	};
	let i = 0;
	for (const a of attrs)
		add('options', i++, {
			source: `<svelte:options ${a} />\n\n<p>x</p>\n`,
			spec: [reqOf(a)],
			description: `<svelte:options ${a}>`
		});
	for (const [a, b] of [['runes', 'runes'], ['runes', 'immutable'], ['css="injected"', 'css="injected"'], ['namespace="svg"', 'namespace="html"']])
		add('options', i++, {
			source: `<svelte:options ${a} ${b} />\n\n<p>x</p>\n`,
			spec: (r) => (r.errors.includes('attribute_duplicate') ? ['attr.duplicate'] : [...new Set([reqOf(a), reqOf(b)])]),
			description: `<svelte:options ${a} ${b}>`
		});
}

// ---- await in function bindings (bind.early.await, async.enable.illegal-directive) ------------
{
	const getters = [
		['an arrow getter', '() => value'],
		['an async arrow getter with await', 'async () => await value'],
		['a parenthesized async arrow getter with await', '(async () => await value)'],
		['an async function expression getter with await', 'async function () { return await value; }'],
		['an arrow getter with an await in a nested function', '() => { const g = async () => await value; return value; }']
	];
	const setters = [
		['an arrow setter', '(v) => (value = v)'],
		['an async arrow setter with await', 'async (v) => { await 1; value = v; }'],
		['an async function expression setter with await', 'async function (v) { await 1; value = v; }'],
		['an arrow setter with an await in a nested function', '(v) => { const g = async () => { await 1; }; value = v; }']
	];
	let i = 0;
	for (const [gn, g] of getters) {
		for (const [sn, s] of setters) {
			for (const async of [true, false]) {
				add('bind-await', i++, {
					source: `<script>\n\tlet value = $state('');\n</script>\n\n<input bind:value={${g}, ${s}} />\n`,
					options: async ? { experimental: { async: true } } : {},
					spec: (r) =>
						r.errors.includes('experimental_async')
							? ['bind.early.await', 'async.enable.required-template']
							: ['bind.early.await', 'async.enable.illegal-directive'],
					description: `A function binding with ${gn} and ${sn}, ${async ? 'with' : 'without'} experimental.async`
				});
			}
		}
	}
}

// ---- for await (mode.for-await, source.tla.for-await) ------------------------------------------
{
	const places = [
		['at the top level of the instance script', (s) => `<script>\n\t${s}\n</script>\n\n<p>x</p>\n`],
		['in a block of the instance script', (s) => `<script>\n\tif (true) {\n\t\t${s}\n\t}\n</script>\n\n<p>x</p>\n`],
		['in an async function of the instance script', (s) => `<script>\n\tasync function f() {\n\t\t${s}\n\t}\n</script>\n\n<p>{typeof f}</p>\n`],
		['at the top level of the module script', (s) => `<script module>\n\t${s}\n</script>\n\n<p>x</p>\n`]
	];
	let i = 0;
	for (const [pn, place] of places) {
		for (const [runes, rn] of [[undefined, 'no runes option'], [true, 'runes: true'], ['rune', 'a rune call']]) {
			for (const async of [true, false]) {
				const extra = runes === 'rune' ? '<script>\n\tlet n = $state(0);\n</script>\n' : '';
				let src = place('for await (const x of []) {}');
				if (extra) {
					if (src.includes('<script module>')) src = src.replace('<p>x</p>', extra + '\n<p>{n}</p>');
					else src = src.replace('<script>\n', '<script>\n\tlet n = $state(0);\n');
				}
				const options = { ...(runes === true ? { runes: true } : {}), ...(async ? { experimental: { async: true } } : {}) };
				add('for-await', i++, {
					source: src,
					options,
					spec: (r) => {
						const ids = ['source.tla.for-await'];
						if (r.errors.includes('experimental_async')) ids.push('async.enable.required-tla');
						if (r.errors.includes('legacy_await_invalid')) ids.push('async.enable.runes-only');
						// the mode does not depend on the for await statement
						if (runes === undefined && pn.startsWith('at the top level of the instance')) ids.push('mode.for-await');
						return ids;
					},
					description: `A for await statement ${pn}, with ${rn}, ${async ? 'with' : 'without'} experimental.async`
				});
			}
		}
	}
}

// ---- svelte:element this ----------------------------------------------------------------------
{
	const values = [
		['a text', 'this="div"'], ['an unquoted text', 'this=div'], ['an expression', 'this={tag}'],
		['a quoted expression', 'this="{tag}"'], ['text and an expression', 'this="h{n}"'],
		['two expressions', 'this="{tag}{n}"'], ['an expression and text', 'this="{tag}x"'],
		['a boolean attribute', 'this'], ['no this attribute', 'class="a"'], ['an empty text', 'this=""']
	];
	let i = 0;
	for (const [vn, v] of values)
		add('element-this', i++, {
			source: `<script>\n\tlet tag = $state('div');\n\tlet n = $state(1);\n</script>\n\n<svelte:element ${v}></svelte:element>\n`,
			spec: (r) => (r.errors.includes('svelte_element_missing_this') ? ['svelte-element.missing-this'] : ['svelte-element.missing-this', 'svelte-element.invalid-this-warning']),
			description: `svelte:element whose this attribute is ${vn}`,
			warnings: true
		});
}

// ---- svelte-ignore comments in scripts (markup.ignore.script, sec-scriptignorecomment) ----------
{
	const forms = [
		['before the declaration', (c) => `<script>\n\t${c}\n\tlet count = 0;\n\tfunction inc() {\n\t\tcount++;\n\t}\n</script>`],
		['before the script', (c) => `${c.replace('//', '<!--').replace(/$/, ' -->')}\n<script>\n\tlet count = 0;\n\tfunction inc() {\n\t\tcount++;\n\t}\n</script>`],
		['before another statement', (c) => `<script>\n\tlet count = 0;\n\t${c}\n\tfunction inc() {\n\t\tcount++;\n\t}\n</script>`],
		['as a block comment before the declaration', (c) => `<script>\n\t${c.replace('// ', '/* ')} */\n\tlet count = 0;\n\tfunction inc() {\n\t\tcount++;\n\t}\n</script>`]
	];
	// only warning codes: a word that is not one is the warning unknown_code or legacy_code
	// (markup.ignore.unknown-code), which the model does not decide
	const comments = ['// svelte-ignore non_reactive_update', '// svelte-ignore a11y_autofocus', '// svelte-ignore a11y_autofocus, non_reactive_update', '// svelte-ignore-next non_reactive_update'];
	let i = 0;
	for (const [fn, form] of forms)
		for (const c of comments)
			add('script-ignore', i++, {
				source: `${form(c)}\n\n<button onclick={inc}>{count}</button>\n`,
				options: { runes: true },
				spec: [fn === 'before the script' ? 'source.script.svelte-ignore' : 'markup.ignore.script', 'state.warn.non-reactive-update'],
				description: `The comment "${c}" ${fn}`,
				warnings: true
			});
}

// ---- module-visible snippets (sec-isexportablesnippet, snippet.export) -------------------------
{
	const bodies = [
		['text', 'hello'], ['its parameter', '{p}'], ['a global', '{Math.PI}'],
		['a binding of the module script', '{m}'], ['a binding of the instance script', '{i}'],
		['another exportable snippet', '{@render other()}'], ['a snippet that is not exportable', '{@render bad()}'],
		['itself', '{@render s(p)}'], ['a store of the module script', '{$store}']
	];
	let i = 0;
	for (const [bn, body] of bodies)
		add('snippet-export', i++, {
			source: `<script module>\n\timport { writable } from 'svelte/store';\n\texport const m = 1;\n\texport const store = writable(0);\n\texport { s };\n</script>\n\n<script>\n\tlet i = $state(0);\n</script>\n\n{#snippet other()}o{/snippet}\n{#snippet bad()}{i}{/snippet}\n{#snippet s(p)}${body}{/snippet}\n`,
			spec: (r) => (r.errors.includes('snippet_invalid_export') ? ['snippet.export.invalid'] : r.errors.length ? ['?'] : ['snippet.export.valid']),
			description: `An exported top-level snippet whose body references ${bn}`
		});
}

// ---- Annex B: slots, let:, svelte:fragment, $: placement, export let ---------------------------
{
	// each with the requirement whose rule it exercises
	const srcs = [
		['a slot named default', '<slot name="default"></slot>', 'legacy.slot.early.name-default'],
		['a slot named by an expression', '<slot name={n}></slot>', 'legacy.slot.early.name'],
		['a slot with a let: directive', '<slot let:x></slot>', 'legacy.slot.early.attribute'],
		['a slot with a bind: directive', '<slot bind:value={n}></slot>', 'legacy.slot.early.attribute'],
		['a slot with a named slot attribute', '<slot name="a" x={n}></slot>', 'legacy.slot.early.attribute'],
		['a slot attribute on a nested element', '<Child><div><p slot="a">x</p></div></Child>', 'legacy.slot-attr.early.placement'],
		['a slot attribute with an expression', '<Child><p slot={n}>x</p></Child>', 'legacy.slot-attr.early.static'],
		['two children with the same slot', '<Child><p slot="a">x</p><p slot="a">y</p></Child>', 'legacy.slot-attr.early.duplicate'],
		['a default slot and content', '<Child><p slot="default">x</p>y</Child>', 'legacy.slot-attr.early.default-duplicate'],
		['svelte:fragment with a slot attribute', '<Child><svelte:fragment slot="a">x</svelte:fragment></Child>', 'legacy.fragment.early.placement'],
		['svelte:fragment outside a component', '<div><svelte:fragment slot="a">x</svelte:fragment></div>', 'legacy.fragment.early.placement'],
		['svelte:fragment without a slot attribute outside a component', '<div><svelte:fragment>x</svelte:fragment></div>', 'legacy.fragment.early.placement'],
		['svelte:fragment at the top level', '<svelte:fragment>x</svelte:fragment>', 'legacy.fragment.early.placement'],
		['svelte:fragment with a class attribute', '<Child><svelte:fragment slot="a" class="x">x</svelte:fragment></Child>', 'legacy.fragment.early.attribute'],
		['svelte:fragment with an on: directive', '<Child><svelte:fragment slot="a" on:click={() => {}}>x</svelte:fragment></Child>', 'legacy.fragment.early.attribute'],
		['let: on svelte:window', '<svelte:window let:x />', 'legacy.let.early.placement'],
		['let: on a component', '<Child let:x>{x}</Child>', 'legacy.let.early.placement'],
		['let: on an element in a component', '<Child><div slot="a" let:x>{x}</div></Child>', 'legacy.let.early.placement'],
		['let: on an element outside a component', '<div let:x>{x}</div>', 'legacy.let.early.placement'],
		['svelte:self at the top level', '<svelte:self />', 'legacy.svelte-self.early.placement'],
		['svelte:self in an if block', '{#if n}<svelte:self />{/if}', 'legacy.svelte-self.early.placement'],
		['svelte:component without this', '<svelte:component />', 'legacy.svelte-component.early.missing-this'],
		['svelte:component with a text this', '<svelte:component this="Child" />', 'legacy.svelte-component.early.invalid-this'],
		['svelte:component with an expression this', '<svelte:component this={Child} />', 'legacy.svelte-component.early.invalid-this']
	];
	let i = 0;
	for (const [what, tmpl, req] of srcs)
		add('legacy', i++, {
			source: `<script>\n\timport Child from './Child.svelte';\n\tlet n = 1;\n</script>\n\n${tmpl}\n`,
			files: { 'Child.svelte': '<slot />\n<slot name="a" x={1} />\n' },
			spec: [req],
			description: `A legacy component with ${what}`
		});
	const P = 'legacy.reactive.invalid-placement';
	const M = 'legacy.reactive.module-dependency';
	const C = 'legacy.reactive.cycle';
	const U = 'legacy.props.unused';
	const cyc = (body) => `<script>\n\tlet x = 0;\n\tlet y = 0;\n\t${body}\n\t$: y = x;\n</script>\n\n<p>{x}{y}</p>\n`;
	const scripts = [
		['$: in a block', '<script>\n\tlet a = 1;\n\tif (a) {\n\t\t$: b = a;\n\t}\n</script>\n\n<p>{a}</p>\n', P],
		['$: in a function', '<script>\n\tlet a = 1;\n\tfunction f() {\n\t\t$: a = 2;\n\t}\n</script>\n\n<p>{a}{typeof f}</p>\n', P],
		['$: in the module script', '<script module>\n\tlet a = 1;\n\t$: a = 2;\n</script>\n\n<p>{a}</p>\n', P],
		['$: depending on a reassigned module binding', '<script module>\n\tlet m = 1;\n\texport function setM(v) {\n\t\tm = v;\n\t}\n</script>\n\n<script>\n\t$: double = m * 2;\n</script>\n\n<p>{double}</p>\n', M],
		['$: depending on a constant module binding', '<script module>\n\tconst m = 1;\n</script>\n\n<script>\n\t$: double = m * 2;\n</script>\n\n<p>{double}</p>\n', M],
		['two $: statements in a cycle', '<script>\n\tlet a = 1;\n\tlet b = 2;\n\t$: a = b + 1;\n\t$: b = a + 1;\n</script>\n\n<p>{a}{b}</p>\n', C],
		['a $: statement that assigns its own dependency', '<script>\n\tlet a = 1;\n\t$: a = a + 1;\n</script>\n\n<p>{a}</p>\n', C],
		['three $: statements in a cycle', '<script>\n\tlet a = 1;\n\tlet b = 1;\n\tlet c = 1;\n\t$: a = c;\n\t$: b = a;\n\t$: c = b;\n</script>\n\n<p>{a}{b}{c}</p>\n', C],
		['three $: statements in a chain', '<script>\n\tlet a = 1;\n\tlet b = 1;\n\tlet c = 1;\n\t$: b = a;\n\t$: c = b;\n</script>\n\n<p>{a}{b}{c}</p>\n', C],
		// the assignments of a reactive statement (sec-legacy-reactive-dependencies) include those
		// inside nested functions, also to their local bindings (matched by name), and only those
		// of assignment and update expressions
		['a $: statement that assigns a local binding of a nested arrow function, in a cycle', cyc('$: {\n\t\tconst f = () => {\n\t\t\tlet x;\n\t\t\tx = y;\n\t\t};\n\t\tf();\n\t}'), C],
		['a $: statement that updates a local binding of a nested function, in a cycle', cyc('$: {\n\t\tfunction g() {\n\t\t\tlet x = 0;\n\t\t\tx++;\n\t\t}\n\t\tg(y);\n\t}'), C],
		['a $: statement that assigns a binding in a nested function, in a cycle', cyc('$: {\n\t\tconst f = () => {\n\t\t\tx = y;\n\t\t};\n\t\tf();\n\t}'), C],
		['a $: statement whose nested function reads only a local binding', cyc('$: {\n\t\tconst f = () => {\n\t\t\tlet y = 1;\n\t\t\tx = y;\n\t\t};\n\t\tf();\n\t}'), C],
		['a $: statement whose nested function reads only a parameter', cyc('$: {\n\t\tconst f = (y) => {\n\t\t\tx = y;\n\t\t};\n\t\tf(1);\n\t}'), C],
		['a $: for-of statement whose head is a binding', cyc('$: for (x of [y]) {}'), C],
		['a $: for-in statement whose head is a binding', cyc('$: for (x in { y }) {}'), C],
		['a $: for-of statement that assigns in its body', cyc('$: for (const k of [y]) {\n\t\tx = k;\n\t}'), C],
		['a $: statement with a compound assignment', cyc('$: x += y;'), C],
		['a $: statement that updates a member of a binding', cyc('$: {\n\t\tx.a++;\n\t\ty;\n\t}'), C],
		['a $: statement that assigns a member of a binding', cyc('$: x.a = y;'), C],
		['an unused export let', '<script>\n\texport let a = 1;\n</script>\n\n<p>x</p>\n', U],
		['a used export let', '<script>\n\texport let a = 1;\n</script>\n\n<p>{a}</p>\n', U],
		['an unused export let read only in a $: statement', '<script>\n\texport let a = 1;\n\t$: console.log(a);\n</script>\n\n<p>x</p>\n', U],
		['an unused export let subscribed as a store', '<script>\n\texport let a;\n</script>\n\n<p>{$a}</p>\n', U],
		['an unused export const', '<script>\n\texport const a = 1;\n</script>\n\n<p>x</p>\n', U],
		['an unused let exported by a specifier', '<script>\n\tlet a = 1;\n\texport { a };\n</script>\n\n<p>x</p>\n', U]
	];
	for (const [what, src, req] of scripts)
		add('legacy', i++, {
			source: src,
			spec: [req],
			description: `A legacy component with ${what}`,
			warnings: true
		});
}

// ---- the model --------------------------------------------------------------------------------
function modelCommand() {
	const exe = path.join(LEAN, '.lake/build/bin/svelte-model');
	// the executable may be older than the library (it links every library of the model); it is
	// used only when asked for
	if (args.includes('--exe') && fs.existsSync(exe)) {
		try {
			const cmds = JSON.parse(execFileSync(exe, ['commands'], { encoding: 'utf8' }));
			if (cmds.some((c) => c.name === 'check' && c.implemented)) return { cmd: exe, args: ['check'] };
		} catch {}
	}
	const elan = path.join(ROOT, '.tools/elan');
	const env = { ...process.env, ELAN_HOME: elan, PATH: `${path.join(elan, 'bin')}:${process.env.PATH}` };
	return { cmd: path.join(elan, 'bin/lake'), args: ['env', 'lean', '--run', path.join(ROOT, 'tools/lean-check/run.lean')], env };
}

const inputs = [];
const viaLean = [];
for (const c of cases) {
	const co = c.options ?? {};
	const options = { runes: co.runes ?? null, customElement: !!co.customElement, experimentalAsync: !!co.experimental?.async };
	try {
		const conv = convert(c.source, co);
		inputs.push(conv);
	} catch {
		viaLean.push(inputs.length);
		let twin = null;
		if (c.twin) {
			if (c.twin.length !== c.source.length) throw new Error(`${c.name}: the twin must have the length of the source`);
			twin = convert(c.twin, co);
		}
		inputs.push({ pending: true, options, twin });
	}
}
if (viaLean.length) {
	const outs = await runAst(viaLean.map((k) => astItem(cases[k].source, { fragments: inputs[k].twin?.syntax.fragments ?? [] })), { command: astCommand() });
	viaLean.forEach((k, j) => {
		const o = outs[j];
		if (!o.ok) inputs[k] = { syntaxError: o.error?.code ?? 'unknown' };
		else {
			const t = inputs[k].twin;
			inputs[k] = { component: o.component, syntax: t?.syntax ?? { externals: [], fragments: [] }, static: t?.static ?? { bound: [], sites: [] }, options: inputs[k].options };
		}
	});
}
const checkable = inputs.map((x, k) => [x, k]).filter(([x]) => !x.syntaxError);
const m = modelCommand();
const res = spawnSync(m.cmd, m.args, { cwd: LEAN, env: m.env ?? process.env, input: JSON.stringify(checkable.map(([x]) => x)), encoding: 'utf8', maxBuffer: 1 << 30 });
if (res.status !== 0 && !res.stdout) throw new Error(res.stderr);
const outs = JSON.parse(res.stdout);
const results = new Map();
checkable.forEach(([, k], j) => results.set(k, outs[j]));

// ---- the tests ---------------------------------------------------------------------------------
if (clean && !dry) fs.rmSync(out, { recursive: true, force: true });
const stats = {};
const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
if (process.env.DEBUG_GEN) cases.forEach((c, k) => console.log(c.name, JSON.stringify(results.get(k) ?? inputs[k].syntaxError).slice(0, 300)));
cases.forEach((c, k) => {
	const r = results.get(k);
	if (!r) return inc(`skipped: syntax error ${inputs[k].syntaxError}`);
	if (r.error) return inc(`skipped: model input error`);
	const errors = [...new Set(r.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code))];
	const warnings = r.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code);
	if (errors.length > 1) return inc('skipped: several error codes');
	const spec = typeof c.spec === 'function' ? c.spec({ errors, warnings, diagnostics: r.diagnostics, mode: r.mode }) : c.spec;
	if (!spec.length || spec.includes('?')) throw new Error(`${c.name}: no requirement for ${JSON.stringify(r.diagnostics)}`);
	let kind;
	let extra = '';
	if (errors.length === 1) {
		kind = 'compile-error';
		extra = `\terror: { code: ${JSON.stringify(errors[0])} }\n`;
	} else if (warnings.length && c.warnings) {
		kind = 'compile-warning';
		extra = `\twarnings: ${JSON.stringify(warnings)}\n`;
	} else if (!warnings.length) {
		kind = 'compile';
		if (c.warnings) extra = `\twarnings: []\n`;
	} else return inc('skipped: warnings outside the family');
	inc(kind);
	if (dry) return;
	const dir = path.join(out, c.name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), c.source);
	for (const [f, text] of Object.entries(c.files ?? {})) fs.writeFileSync(path.join(dir, f), text);
	const options = c.options && Object.keys(c.options).length ? `\tcompileOptions: ${JSON.stringify(c.options)},\n` : '';
	const mode = r.mode;
	fs.writeFileSync(
		path.join(dir, 'test.js'),
		`// Generated by tools/gen-lean-static-tests.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check\`; mode ${mode}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n` +
			`\tspec: ${JSON.stringify(spec)},\n` +
			`\tdescription: ${JSON.stringify(c.description + ' (generated from the Lean model)')},\n` +
			`\tkind: '${kind}',\n` +
			options +
			extra.replace(/\n$/, '') +
			(extra ? '\n' : '') +
			`});\n`
	);
});
console.log(JSON.stringify({ cases: cases.length, viaLeanParser: viaLean.length, ...stats }, null, 1));
