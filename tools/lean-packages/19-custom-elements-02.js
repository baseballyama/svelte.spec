#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-19-custom-elements-02) for the static
 * semantics of custom element components from the Lean model
 * (formal/lean/SvelteElements/Pkg19CustomElements02.lean, `svelte-model
 * elements-pkg-19-custom-elements-02`):
 *
 * - slot-*, render-*: slot elements, render tags and `$$slots`, for the values of the compile option
 *   and of the `customElement` attribute (ce.compile.slot-no-deprecation,
 *   ce.compile.slot-and-render-tag, ce.compile.option-alone, ce.compile.null);
 * - alone-*, null-*: what the client module defines (ce.compile.option-alone, ce.compile.null);
 * - boolean-*: the inferred type of listed props and the values of their attributes
 *   (ce.compile.boolean-inference).
 *
 * The input is that of `check-unified` (tools/lean-check/unified-run.js): the abstract syntax, the
 * answers about JavaScript and the ECMAScript syntax trees of the scripts, with a program on a host.
 * Not tested, because svelte 5.59.2 differs from the model there: a module variable that a top-level
 * snippet block of the same name shadows, a listed name that is a `var` declared in a nested block or
 * in the head of a `for` statement, and a listed name that is the local name of a renamed prop.
 *
 * The script fails if `checkAll`, which the theorems are about, and the unified check do not give the
 * same codes.
 *
 *   node tools/lean-packages/19-custom-elements-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { sideTable } from '../lean-check/unified.js';
import { BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '19-custom-elements-02';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const ALONE = 'ce.compile.option-alone';
const NULL = 'ce.compile.null';
const SLOT = 'ce.compile.slot-no-deprecation';
const RENDER = 'ce.compile.slot-and-render-tag';
const BOOLEAN = 'ce.compile.boolean-inference';

/** The values of the compile option: source text in the test, value. @type {Record<string, [string, any]>} */
const OPTIONS = {
	absent: ['', undefined],
	false: ['false', false],
	true: ['true', true],
	'returns-true': ['() => true', () => true],
	'returns-false': ['() => false', () => false]
};
/** The `svelte:options` elements. @type {Record<string, string>} */
const ATTRIBUTES = {
	none: '',
	null: '<svelte:options customElement={null} />\n',
	'null-quoted': '<svelte:options customElement="{null}" />\n',
	'null-parens': '<svelte:options customElement={(null)} />\n',
	tag: '<svelte:options customElement="ce-f-p1902-static" />\n',
	'object-parens': "<svelte:options customElement={({ tag: 'ce-f-p1902-static' })} />\n",
	object: "<svelte:options customElement={{ tag: 'ce-f-p1902-static' }} />\n",
	untagged: '<svelte:options customElement={{}} />\n'
};

/**
 * @typedef {{ name: string, spec: string[], description: string, source: string, option: string, runes?: boolean }} StaticCase
 * @typedef {StaticCase & {
 *   tag?: string,
 *   props?: Array<{ name: string, local?: string, fallback?: string, bindable?: boolean }>,
 *   names?: string[], legacy?: boolean, steps: any[] }} HostCase
 */
/** @type {StaticCase[]} */
const statics = [];
/** @type {HostCase[]} */
const hosts = [];

// ---- slot elements, render tags and $$slots ----------------------------------------------------
/** @param {string} attribute @param {string} option */
const specOf = (attribute, option) =>
	attribute.startsWith('null') ? [NULL] : ['tag', 'object', 'object-parens'].includes(attribute) && option !== 'true' ? [ALONE] : [];
/** The template of the slot-* cases: slot elements at several depths. */
const SLOTS = `<slot />
{#if 1}<div><slot name="a">b</slot></div>{:else}<slot name="c" />{/if}
{#snippet s()}<slot name="d" />{/snippet}
`;
/** @type {Array<[string, string]>} */
const COMBINATIONS = [
	['none', 'absent'], ['none', 'true'], ['none', 'returns-true'], ['none', 'returns-false'],
	['null', 'absent'], ['null', 'true'], ['null-quoted', 'false'],
	['tag', 'absent'], ['tag', 'false'], ['tag', 'true'], ['object', 'returns-false'], ['object', 'returns-true'], ['untagged', 'false'],
	['null-parens', 'absent'], ['null-parens', 'true'], ['object-parens', 'false']
];
/** @param {string} attribute @param {string} option */
const words = (attribute, option) =>
	`${{ none: 'no customElement attribute', null: 'customElement={null}', 'null-quoted': 'customElement="{null}"', 'null-parens': 'customElement={(null)}', 'object-parens': 'a parenthesized customElement object with a tag', tag: 'a tag as customElement attribute', object: 'a customElement object with a tag', untagged: 'a customElement object without a tag' }[attribute]} and ${option === 'absent' ? 'no compile option' : `the compile option ${OPTIONS[option][0]}`}`;
for (const [a, o] of COMBINATIONS)
	statics.push({ name: `slot-${a}-${o}`, spec: [SLOT, ...specOf(a, o)], option: o, runes: true, source: ATTRIBUTES[a] + SLOTS, description: `Slot elements in a runes-mode component with ${words(a, o)}` });
for (const [a, o] of /** @type {Array<[string, string]>} */ ([['none', 'absent'], ['null', 'false'], ['tag', 'false']]))
	statics.push({ name: `slot-legacy-${a}-${o}`, spec: [SLOT, ...specOf(a, o)], option: o, source: ATTRIBUTES[a] + SLOTS.split('\n').slice(0, 2).join('\n') + '\n', description: `Slot elements in a legacy-mode component with ${words(a, o)}` });

const PROPS_A = '<script>\n\tlet { a } = $props();\n</script>\n\n';
for (const [a, o] of /** @type {Array<[string, string]>} */ ([
	['none', 'absent'], ['none', 'true'], ['none', 'returns-true'], ['none', 'returns-false'], ['null', 'false'], ['null', 'true'],
	['tag', 'absent'], ['tag', 'true'], ['object', 'false'], ['untagged', 'returns-false']
]))
	statics.push({ name: `render-slot-${a}-${o}`, spec: [RENDER, SLOT, ...specOf(a, o)], option: o, source: `${ATTRIBUTES[a]}${PROPS_A}{#if a}<p>{@render a()}</p>{/if}\n<slot />\n`, description: `A slot element and a render tag in a runes-mode component with ${words(a, o)}` });
for (const [a, o] of /** @type {Array<[string, string]>} */ ([['none', 'absent'], ['tag', 'true']]))
	statics.push({ name: `render-slot-legacy-${a}-${o}`, spec: [RENDER, ...specOf(a, o)], option: o, source: `${ATTRIBUTES[a]}<script>\n\texport let a;\n</script>\n\n<slot />\n{@render a?.()}\n`, description: `A slot element and a render tag in a legacy-mode component with ${words(a, o)}` });
statics.push(
	{ name: 'render-slots-object-tag', spec: [RENDER], option: 'true', source: `${ATTRIBUTES.tag}<script>\n\texport let a;\n</script>\n\n{#if $$slots.b}c{/if}\n{@render a?.()}\n`, description: '$$slots and a render tag without a slot element in a custom element component' },
	{ name: 'render-slots-object-and-slot-tag', spec: [RENDER], option: 'true', source: `${ATTRIBUTES.tag}<script>\n\texport let a;\n\tconst b = $$slots.b;\n</script>\n\n<slot />{b}\n{@render a?.()}\n`, description: '$$slots in the script, a slot element and a render tag in a custom element component' },
	{ name: 'slots-object-and-slot-tag', spec: [RENDER, ALONE], option: 'false', source: `${ATTRIBUTES.tag}{#if $$slots.b}<slot name="b" />{/if}\n`, description: '$$slots and a slot element without a render tag in a custom element component' }
);

// ---- the client module, and the inferred types -------------------------------------------------
const step = {
	set: (/** @type {string} */ name, /** @type {string} */ value) => ({ op: 'setAttr', name, value }),
	remove: (/** @type {string} */ name) => ({ op: 'removeAttr', name }),
	connect: { op: 'connect' }, settle: { op: 'settle' }, flush: { op: 'flush' }
};
/** A program that sets the attributes of the names before the connection, removes them, and sets them again. @param {string[]} names */
const program = (names) => [
	...names.map((n) => step.set(n, 'false')), step.connect, step.settle,
	...names.map((n) => step.remove(n)), step.flush,
	...names.map((n) => step.set(n, '')), step.flush
];
/** @param {Omit<HostCase, 'source' | 'steps'> & { before?: string, script: string, module?: string, config?: Record<string, string>, ts?: boolean, attribute?: string }} c */
function host(c) {
	const { before = '', script, module, config = {}, ts, attribute, ...rest } = c;
	const names = c.names ?? [];
	const props = c.props ?? [];
	const lang = ts ? ' lang="ts"' : '';
	const options = attribute ?? `{{ tag: '${c.tag}', props: { ${names.map((n) => `${n}: ${config[n] ?? '{}'}`).join(', ')} } }}`;
	const indent = (/** @type {string} */ s) => s.split('\n').map((l) => (l ? '\t' + l : l)).join('\n');
	const others = names.filter((n) => !props.some((p) => p.name === n));
	const restName = c.legacy ? '$$restProps' : 'rest';
	const source =
		`<svelte:options customElement=${options} />\n\n${before}` +
		(module ? `<script module${lang}>\n${indent(module)}\n</script>\n\n` : '') +
		(script ? `<script${lang}>\n${indent(script)}\n</script>\n\n` : '') +
		(names.length && script
			? `<p>{[${props.map((p) => p.local ?? p.name).join(', ')}].map((v) => typeof v + ':' + v).join()}</p>` +
				`<q>{${JSON.stringify(others).replaceAll('"', "'")}.map((k) => typeof ${restName}[k] + ':' + ${restName}[k]).join()}</q>\n`
			: '<p>a</p>\n');
	hosts.push({ ...rest, source, steps: names.length ? program(names) : [step.connect, step.settle] });
}

for (const [k, option, attribute, what] of /** @type {const} */ ([
	['string', 'false', '"ce-f-p1902-string"', 'a customElement attribute with a static tag and the option false'],
	['object', 'absent', "{{ tag: 'ce-f-p1902-object' }}", 'a customElement object with a tag and no compile option'],
	['function', 'returns-false', '"ce-f-p1902-function"', 'a static tag and an option that returns false']
]))
	host({ name: `alone-${k}`, tag: `ce-f-p1902-${k}`, spec: [ALONE], option, attribute, script: '', description: `The client module defines the tag of a component with ${what}` });
host({ name: 'null-option-false', spec: [NULL], option: 'false', attribute: '{null}', script: '', description: 'customElement={null} without the compile option: the component has no element property' });
host({ name: 'null-option-true', spec: [NULL], option: 'true', attribute: '{null}', script: '', description: 'customElement={null} with the compile option true: a custom element component without a tag' });

host({
	name: 'boolean-fallbacks', tag: 'ce-f-p1902-fallbacks', spec: [BOOLEAN], option: 'true',
	names: ['off', 'on', 'text', 'zero', 'not', 'none', 'empty', 'key', 'typed'], config: { typed: "{ type: 'String' }" },
	script: "let {\n\toff = false, on = $bindable(true), text = 'true', zero = 0, not = !1, none, empty = $bindable(),\n\tkey: other = false, typed = true, ...rest\n} = $props();",
	props: [
		{ name: 'off', fallback: 'false' }, { name: 'on', fallback: 'true', bindable: true }, { name: 'text', fallback: 's:true' }, { name: 'zero', fallback: 'i:0' },
		{ name: 'not', fallback: 'false' }, { name: 'none' }, { name: 'empty', bindable: true }, { name: 'key', local: 'other', fallback: 'false' }, { name: 'typed', fallback: 'true' }
	],
	description: 'The inferred type of listed props by their fallbacks: a Boolean literal, also in $bindable, against other expressions, a renamed prop and a configured type'
});
host({
	name: 'boolean-variables', tag: 'ce-f-p1902-variables', spec: [BOOLEAN], option: 'true',
	names: ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k'], runes: true,
	module: 'let e = false;\nlet f = false;\nconst g = true, h = $state(true);',
	script: 'let { ...rest } = $props();\nlet a = true;\nconst b = false;\nlet c = $state(false);\nlet d = $derived(true);\nlet f = 1;\nvar i = 1;\nvar i = false;\nfunction fn() {\n\tlet j = true;\n\treturn j;\n}\nlet { k } = { k: true };',
	description: 'The inferred type of listed names that are not props, by the variables of the scripts: initializers, runes, the module script, shadowing by the instance script, var declarations, a local variable of a function and a pattern'
});
host({
	name: 'boolean-legacy', tag: 'ce-f-p1902-legacy', spec: [BOOLEAN], option: 'false', legacy: true,
	names: ['a', 'b', 'c', 'd', 'e', 'f'],
	module: 'let f = true;',
	script: 'export let a = false;\nexport let b = 0;\nexport let c;\nlet d = true;\n$: e = false;',
	props: [{ name: 'a', fallback: 'false' }, { name: 'b', fallback: 'i:0' }, { name: 'c' }],
	description: 'The inferred type of listed names in a legacy-mode component: exported and other variables, a variable declared by a reactive statement, and a variable of the module script'
});
host({
	name: 'boolean-declarations', tag: 'ce-f-p1902-declarations', spec: [BOOLEAN], option: 'true', runes: true,
	names: ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'],
	module: 'let b = false;\nlet c = false;\nexport const g = false;\nlet h = false;',
	script: 'let { h, ...rest } = $props();\nlet a = false;\na = true;\nfunction b() {}\nclass c {}\nlabel: var d = true;\nlet { e } = false;\nlet f = `true`;',
	props: [{ name: 'h' }],
	description: 'The inferred type of listed names by other declarations: a reassigned variable, a function, a class and a prop that shadow variables of the module script, a labelled var declaration, an exported constant of the module script, a pattern whose initializer is a Boolean literal and a template literal'
});
host({
	name: 'boolean-duplicate-keys', tag: 'ce-f-p1902-duplicate', spec: [BOOLEAN], option: 'true',
	names: ['a', 'b', 'c'], runes: true,
	attribute: "{{ tag: 'ce-f-p1902-duplicate', props: { a: { type: 'String' }, b: {}, a: {}, b: { type: 'String' }, c: {}, c: {} } }}",
	script: 'let { ...rest } = $props();\nlet a = false, b = false, c = false;',
	description: 'The inferred type of a name that the props configuration lists twice: only the last property with the key counts, as in every object literal'
});
host({
	name: 'boolean-legacy-exports', tag: 'ce-f-p1902-legacy-exports', spec: [BOOLEAN], option: 'true', legacy: true,
	names: ['a', 'b', 'c', 'd', 'e'],
	module: 'export let d = false;\nlet e = true;',
	script: 'export var a = true;\nlet b = false;\nexport { b };\nexport let c = \'true\';\n$: e = 1;',
	props: [{ name: 'a', fallback: 'true' }, { name: 'b', fallback: 'false' }, { name: 'c', fallback: 's:true' }],
	description: 'The inferred type of listed names in a legacy-mode component: export var, an export statement, another initializer and variables of the module script'
});
host({
	name: 'boolean-typescript', tag: 'ce-f-p1902-typescript', spec: [BOOLEAN], option: 'true', ts: true,
	names: ['a', 'b', 'c', 'd'],
	script: 'let { a = false as boolean, b = 1 as number, ...rest }: Record<string, unknown> = $props();\nlet c: boolean = true;\nconst d = <boolean>(false);',
	props: [{ name: 'a', fallback: 'false' }, { name: 'b', fallback: 'i:1' }],
	description: 'The inferred type of listed names in a TypeScript component: type assertions around a Boolean literal are erased'
});

// ---- the model ---------------------------------------------------------------------------------
/** @param {StaticCase} c */
const optionsOf = (c) => {
	const v = OPTIONS[c.option][1];
	return { ...(c.runes ? { runes: true } : {}), ...(v === undefined ? {} : { customElement: v }) };
};
/** @param {StaticCase} c */
const optionsText = (c) => {
	const text = OPTIONS[c.option][0];
	const parts = [...(c.runes ? ['runes: true'] : []), ...(text ? [`customElement: ${text}`] : [])];
	return parts.length ? `\tcompileOptions: { ${parts.join(', ')} },\n` : '';
};
const warnings = warningCodes(ROOT);
/** @param {StaticCase} c */
function inputOf(c) {
	const options = optionsOf(c);
	const x = extInput(codesInput(convert(c.source, options), c.source, options, { filename: 'main.svelte', warnings }), c.source);
	return { ...x, side: sideTable(c.source) };
}
const inputs = [
	...statics.map(inputOf),
	...hosts.map((c) => ({
		...inputOf(c),
		fallbacks: (c.props ?? []).flatMap((p) => (p.fallback ? [[p.name, p.fallback]] : [])),
		bindable: (c.props ?? []).filter((p) => p.bindable).map((p) => p.name),
		steps: c.steps, observe: c.names ?? [], lower: []
	}))
];
const outs = JSON.parse(execFileSync(BIN, [`elements-pkg-${KEY}`], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 29 }));

/** The error codes and the warning codes of a case. @param {StaticCase} c @param {any} r */
function codesOf(c, r) {
	const list = (/** @type {any[]} */ ds) => ds.map((d) => `${d.severity} ${d.code}`).sort();
	if (list(r.diagnostics).join() !== list(r.unified).join())
		throw new Error(`${c.name}: checkAll gives ${list(r.diagnostics)}, the unified check ${list(r.unified)}`);
	const of = (/** @type {boolean} */ error) => r.diagnostics.filter((/** @type {any} */ d) => (d.severity === 'error') === error).map((/** @type {any} */ d) => d.code).sort();
	const errors = [...new Set(of(true))];
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	return { error: errors[0], warnings: of(false) };
}

// ---- the tests ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const header =
	`// Generated by tools/lean-packages/${KEY}.js from the Lean model of custom element components\n` +
	`// (formal/lean/SvelteElements/Pkg19CustomElements02.lean, Annex D.12). Do not edit: regenerate.\n` +
	`import { defineTest } from '#harness';\n\n`;
/** @param {string[]} spec @param {string} text */
const lead = (spec, text) => `export default defineTest({\n\tspec: ${JSON.stringify(spec)},\n\tdescription: ${JSON.stringify(text)},\n`;

statics.forEach((c, k) => {
	const { error, warnings } = codesOf(c, outs[k]);
	const result = error
		? `\tkind: 'compile-error',\n${optionsText(c)}\terror: { code: '${error}' }\n`
		: warnings.length
			? `\tkind: 'compile-warning',\n${optionsText(c)}\twarnings: ${JSON.stringify(warnings)}\n`
			: `\tkind: 'compile',\n${optionsText(c)}\twarnings: []\n`;
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(`${c.name}/test.js`, header + lead(c.spec, `${c.description} (generated from the Lean model)`) + result + '});\n');
});

hosts.forEach((c, k) => {
	const r = outs[statics.length + k];
	const { error, warnings } = codesOf(c, r);
	if (error || r.threw) throw new Error(`${c.name}: ${error ?? r.threw}`);
	if (r.host && r.host.declared.join() !== (c.props ?? []).map((p) => p.name).join()) throw new Error(`${c.name}: declared props ${r.host.declared}`);
	const main = `<script>\n\timport Child from './Child.svelte';\n\n\texport const element = Child.element;\n</script>\n${r.element ? '' : '\n<Child />\n'}`;
	let body = `\t\tassert.equal(typeof instance.element, '${r.element ? 'function' : 'undefined'}');\n`;
	if (c.tag) {
		if (r.registry.length !== 1 || r.registry[0][0] !== c.tag || !r.registry[0][1]) throw new Error(`${c.name}: registry ${JSON.stringify(r.registry)}`);
		body += `\t\tassert.equal(customElements.get('${c.tag}'), instance.element);\n`;
	} else if (r.registry.length) throw new Error(`${c.name}: registry ${JSON.stringify(r.registry)}`);
	if (!r.element) body += `\t\tassert.htmlEqual(target.innerHTML, '<p>a</p>');\n`;
	const names = c.names ?? [];
	let data = '';
	if (names.length) {
		const observed = r.host.steps.flatMap((/** @type {any} */ s, /** @type {number} */ i) => {
			if (s.error) throw new Error(`${c.name}: ${s.error}`);
			if (!['settle', 'flush'].includes(c.steps[i].op)) return [];
			const values = Object.fromEntries([...s.content.values, ...s.content.rest]);
			return [Object.fromEntries(names.map((n) => [n, values[n] ?? 'undefined:undefined']))];
		});
		const declared = (c.props ?? []).map((p) => p.name);
		data =
			`/** The names of the \`props\` configuration: the declared props, and the others, which the component\n *  reads through a rest element. */\n` +
			`const declared = ${JSON.stringify(declared)};\nconst others = ${JSON.stringify(names.filter((n) => !declared.includes(n)))};\n\n` +
			`/** The value of each name in the instance when every attribute is "false", after their removal, and\n *  when every attribute is empty. */\n` +
			`const expected = [\n${observed.map((/** @type {any} */ o) => `\t${JSON.stringify(o)}`).join(',\n')}\n];\n\n`;
		body +=
			`\t\tconst el = document.createElement('${c.tag}');\n` +
			`\t\tconst verify = (values, when) => {\n` +
			`\t\t\tconst read = (tag, names) => Object.fromEntries(el.shadowRoot.querySelector(tag).textContent.split(',').map((v, i) => [names[i], v]).filter(([n]) => n));\n` +
			`\t\t\tassert.deepEqual({ ...read('p', declared), ...read('q', others) }, Object.fromEntries([...declared, ...others].map((n) => [n, values[n]])), when);\n\t\t};\n` +
			`\t\tfor (const n of [...declared, ...others]) el.setAttribute(n, 'false');\n\t\tdocument.body.append(el);\n\t\tawait new Promise((r) => setTimeout(r, 0));\n\t\tverify(expected[0], 'attributes set to "false"');\n` +
			`\t\tfor (const n of [...declared, ...others]) el.removeAttribute(n);\n\t\tflushSync();\n\t\tverify(expected[1], 'attributes removed');\n` +
			`\t\tfor (const n of [...declared, ...others]) el.setAttribute(n, '');\n\t\tflushSync();\n\t\tverify(expected[2], 'empty attributes');\n\t\tel.remove();\n`;
	}
	const args = ['assert', 'instance', ...(r.element ? [] : ['target']), ...(names.length ? ['flushSync'] : [])].join(', ');
	files.set(`${c.name}/Child.svelte`, c.source);
	files.set(`${c.name}/main.svelte`, main);
	files.set(
		`${c.name}/test.js`,
		header + data + lead(c.spec, `${c.description} (generated from the Lean model; client only: custom element classes exist only on the client)`) +
			`\tkind: 'runtime',\n\tmodes: ['client'],\n${optionsText(c)}${warnings.length ? `\twarnings: ${JSON.stringify(warnings)},\n` : ''}\n\t${names.length ? 'async ' : ''}test({ ${args} }) {\n${body}\t}\n});\n`
	);
});

// ---- the files ---------------------------------------------------------------------------------
const all = [...statics, ...hosts];
if (new Set(all.map((c) => c.name)).size !== all.length) throw new Error('two cases have the same name');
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
	console.log(`90-formal-pkg-${KEY}: ${all.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`90-formal-pkg-${KEY}: ${all.length} tests`);
}
