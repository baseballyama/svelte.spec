#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-03) for the component that a
 * component element denotes and for static and dynamic component elements (chapter 15) from the Lean
 * models.
 *
 * The expected components on mount and after each step are those that `svelte-model component-names`
 * computes (formal/lean/SvelteRender/Pkg15Components03*.lean); the warnings are those of `check`
 * (formal/lean/SvelteStatic), which the same command reports. Families:
 *
 * - name-*: undotted names (component.name.capitalized): letters outside ASCII and `$`, and the
 *   bindings of scripts, blocks and tags, shadowed and not;
 * - dotted-*: property names of any number after the root (component.name.dotted);
 * - unresolved-*: globals, and names without a binding and a global (component.name.unresolved);
 * - static-*: runes mode, bindings that are not reactive and are reassigned
 *   (component.dynamic.static), with the warning in static-warning-*;
 * - legacy-*: legacy mode (component.dynamic.legacy);
 * - dynamic-*: runes mode, reactive bindings and dotted names (component.dynamic.reactive,
 *   component.name.evaluation);
 * - instantiated-*: elements in if and key blocks that are created, destroyed and created again after
 *   assignments: the expression is evaluated when the element is instantiated
 *   (component.name.evaluation, component.dynamic.static, component.dynamic.legacy).
 *
 * The script of a component and the entries of the model input come from one list of declarations
 * (`DECLS`). The abstract syntax is the one that the model constructs from its own parse of the
 * source text (`svelte-model ast`); that of tools/lean-check/convert.js must give the same output.
 *
 *   node tools/lean-packages/15-components-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-03';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/** The component files: each renders its name and logs its instantiation. */
const COMPONENTS = ['A', 'B', 'C'];

/**
 * A declaration: its line in the script (or none, for a declaration tag of the template) and the
 * entry of the model input.
 * @typedef {{ code: string, entry: any }} Decl
 */
/** @param {Record<string, string>} props */
const literal = (props) => `{ ${Object.entries(props).map(([k, v]) => `${k}: ${v}`).join(', ')} }`;
const DECLS = {
	/** An import. @param {string} name @param {string} file @returns {Decl} */
	component: (name, file) => ({ code: `import ${name} from './${file}.svelte';`, entry: { name, kind: 'component', text: file } }),
	/** A variable; `init` is the declaration without its initializer. @param {string} decl @param {string} text @param {string} [rune] @returns {Decl} */
	value: (decl, text, rune) => ({ code: `${decl} = ${rune ? `${rune}(${text})` : text};`, entry: { name: decl.split(' ').at(-1), kind: 'value', text } }),
	/** A prop, with a default value. @param {string} name @param {string} text @returns {Decl} */
	prop: (name, text) => ({ code: `let { ${name} = ${text} } = $props();`, entry: { name, kind: 'value', text } }),
	/** @param {string} name @param {string} text @returns {Decl} */
	derived: (name, text) => ({ code: `const ${name} = $derived(${text});`, entry: { name, kind: 'derived', text } }),
	/** @param {string} name @param {string} text @returns {Decl} */
	derivedBy: (name, text) => ({ code: `const ${name} = $derived.by(() => ${text});`, entry: { name, kind: 'derived', text } }),
	/** An object, a state proxy if `proxy`. @param {string} decl @param {Record<string, string>} props @param {boolean} [proxy] @returns {Decl} */
	object: (decl, props, proxy = false) => ({
		code: `${decl} = ${proxy ? `$state(${literal(props)})` : literal(props)};`,
		entry: { name: decl.split(' ').at(-1), kind: 'object', props: Object.entries(props), proxy }
	}),
	/** A property of the global object. @param {string} name @param {string} text @returns {Decl} */
	global: (name, text) => ({ code: `globalThis.${name} = ${text};`, entry: { name, kind: 'value', text, isGlobal: true } }),
	/** A declaration tag of the template. @param {string} name @param {'value' | 'derived'} kind @param {string} text @returns {Decl} */
	tag: (name, kind, text) => ({ code: '', entry: { name, kind, text } })
};
const { component, value, prop, derived, derivedBy, object, global, tag } = DECLS;

/** @typedef {{ name: string, decls: Decl[], template: string, runes: boolean, steps: Array<Array<[string, string]>>, spec: string[], description: string, warning?: boolean, module?: number }} Case */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} description @param {Decl[]} decls @param {string} template @param {Case['steps']} [steps] @param {Partial<Case>} [more] */
const add = (name, spec, description, decls, template, steps = [], more = {}) => cases.push({ name, spec: spec.map((s) => `component.${s}`), description, decls, template, steps, runes: true, ...more });

const MODES = /** @type {const} */ ([[true, 'runes', 'in runes mode'], [false, 'legacy', 'in legacy mode']]);

// ---- names -------------------------------------------------------------------------------------
for (const [runes, mode, where] of MODES) {
	add(`name-letters-${mode}`, ['name.capitalized'], `Component elements whose names start with letters outside ASCII and contain $, _ and digits ${where}`, [component('Écran', 'A'), component('Ωmega_1', 'B'), component('A$b$', 'C'), component('Жук', 'B')], '<Écran /><Ωmega_1 /><A$b$ /><Жук />', [], { runes });
	/** @type {Array<[string, string, string]>} */
	const scopes = [
		['each', '{#each [B, C] as X}<X />{/each}<X />', 'the context of an each block'],
		['each-pattern', '{#each [{ X: B, y: C }] as { X, y: Y }}<X /><Y />{/each}<X />', 'the names of the pattern of an each block'],
		['snippet', '{#snippet s(X, Y)}<X /><Y />{/snippet}{@render s(B, C)}{@render s(C, X)}<X />', 'the parameters of a snippet'],
		['const', '{#if true}<X />{@const X = C}<X />{/if}<X />', 'a const tag, before and after it'],
		['await', '{#await B then X}<X />{/await}<X />', 'the value of an await block'],
		['nested', '{#each [B] as X}{#snippet s(Y)}{#each [Y] as X}<X />{/each}<X />{/snippet}{@render s(C)}{/each}<X />', 'the innermost of the bindings of nested blocks']
	];
	for (const [key, template, what] of scopes) add(`name-scope-${key}-${mode}`, ['name.capitalized', 'name.evaluation'], `Component elements named by ${what}, which has the name of an import ${where}`, [component('X', 'A')], template, [], { runes });
}

// ---- dotted names ------------------------------------------------------------------------------
for (const [runes, mode, where] of MODES) {
	const plain = value('const ui', '{ Card: A, group: { list: { Item: B } }, item: C }');
	add(`dotted-depth-${mode}`, ['name.dotted'], `Component names with one to three property names, with a lowercase root and lowercase property names ${where}`, [plain, value('const Kit', '{ Card: B }')], '<ui.Card /><ui.item /><ui.group.list.Item /><Kit.Card />', [], { runes });
	add(`dotted-scope-${mode}`, ['name.dotted', 'name.evaluation'], `Component names whose root is a binding of a block that has the name of a variable of the script ${where}`, [plain], '{#each [{ Card: C }, { Card: B }] as ui}<ui.Card />{/each}{#snippet s(ui)}<ui.x.Card />{/snippet}{@render s({ x: { Card: B } })}{#if true}{@const ui = { Card: C }}<ui.Card />{/if}<ui.Card />', [], { runes });
	add(`dotted-throws-${mode}`, ['name.dotted', 'name.evaluation'], `A component name with a property of an undefined property throws ${where}`, [plain], '<ui.missing.Item />', [], { runes });
}

// ---- names without a binding -------------------------------------------------------------------
for (const [runes, mode, where] of MODES) {
	add(`unresolved-global-${mode}`, ['name.unresolved', 'name.dotted'], `Component names that denote properties of the global object, inside and outside blocks ${where}`, [global(`Global_${mode}`, 'A'), global(`global_${mode}`, '{ Card: B }')], `<Global_${mode} />{#each [C] as X}<Global_${mode} /><X /><global_${mode}.Card />{/each}`, [], { runes });
	add(`unresolved-throws-${mode}`, ['name.unresolved'], `A component name without a binding and without a global variable compiles, and throws a ReferenceError ${where}`, [], '<Missing />', [], { runes });
	add(`unresolved-throws-dotted-${mode}`, ['name.unresolved', 'name.dotted'], `A dotted component name whose root has no binding, in the scope of the element, and no global variable compiles, and throws a ReferenceError ${where}`, [], '{#each [{ Card: A }] as missing}<missing.Card />{/each}<missing.Card />', [], { runes });
}

// ---- static elements in runes mode -------------------------------------------------------------
{
	/** @type {Array<[string, Decl[], string, Case['steps'], string]>} */
	const statics = [
		['let', [value('let X', 'A')], '<X />{#each [1] as i}<X />{/each}', [[['X', 'B']], [['X', 'C']]], 'a let variable without a rune'],
		['var', [value('var X', 'A')], '<X />', [[['X', 'B']]], 'a var variable without a rune'],
		['reactive-shadow', [value('let X', 'A'), value('let Y', 'B', '$state')], '{#each [Y] as X}<X />{/each}<X />', [[['X', 'C']], [['Y', 'C']]], 'a let variable without a rune, next to an each block whose context has the same name']
	];
	for (const [key, decls, template, steps, what] of statics) {
		add(`static-${key}`, ['dynamic.static'], `Component elements named by ${what} that is reassigned do not switch in runes mode`, decls, template, steps);
		add(`static-warning-${key}`, ['dynamic.static'], `The warning for ${what} that is reassigned and that a component element names`, decls, template, steps, { warning: true });
	}
	add('static-tag', ['dynamic.static', 'name.evaluation'], 'A component element named by a declaration tag without a rune does not follow the state that its initializer read', [value('let Y', 'A', '$state'), tag('X', 'value', 'Y')], '{const X = Y}<X /><Y />', [[['Y', 'B']]]);
}

// ---- legacy mode -------------------------------------------------------------------------------
{
	/** @type {Array<[string, Decl[], string, Case['steps'], string]>} */
	const legacy = [
		['let', [value('let X', 'A')], '<X />{#each [1] as i}<X />{/each}', [[['X', 'B']], [['X', 'C']]], 'a top-level variable that is reassigned'],
		['export', [value('export let X', 'A')], '<X />', [[['X', 'B']]], 'a prop that is reassigned'],
		['dotted', [object('let ui', { Card: 'A', Item: 'B' }), object('let other', { Card: 'C', Item: 'C' })], '<ui.Card /><ui.Item />', [[['ui.Card', 'C']], [['ui', 'other']]], 'properties of an object that are assigned and of a variable that is reassigned'],
		['blocks', [value('let Y', 'A')], '{#each [Y] as X}<X />{/each}{#snippet s(X)}<X />{/snippet}{@render s(Y)}{#if true}{@const X = Y}<X />{/if}', [[['Y', 'B']]], 'the bindings of blocks and tags whose values change']
	];
	for (const [key, decls, template, steps, what] of legacy) add(`legacy-${key}`, ['dynamic.legacy'], `Component elements named by ${what} do not switch in legacy mode`, decls, template, steps, { runes: false });
}

// ---- dynamic elements --------------------------------------------------------------------------
{
	/** @type {Array<[string, Decl[], string, Case['steps'], string]>} */
	const dynamic = [
		['state', [value('let X', 'A', '$state')], '<X />{#each [1] as i}<X />{/each}', [[['X', 'B']], [['X', 'B']], [['X', 'C'], ['X', 'B']], [['X', 'A']]], 'a state binding, also set to the same component'],
		['nullish', [value('let X', 'null', '$state.raw')], '<X />', [[['X', 'A']], [['X', 'undefined']], [['X', 'null']], [['X', 'A']]], 'a raw state binding that is null, a component and undefined'],
		['prop', [prop('X', 'A')], '<X />', [[['X', 'B']]], 'a prop that is reassigned'],
		['derived', [value('let on', 'false', '$state'), value('let n', '1', '$state'), derived('X', 'on ? B : A')], '<X />', [[['on', 'true']], [['n', '2']], [['on', 'false']]], 'a derived binding'],
		['derived-by', [value('let on', 'false', '$state'), derivedBy('X', 'on ? B : A')], '<X />', [[['on', 'true']], [['on', 'false']]], 'a binding of $derived.by'],
		['proxy', [object('const ui', { Card: 'A', Item: 'B' }, true)], '<ui.Card /><ui.Item />', [[['ui.Card', 'C']], [['ui.Item', 'null']], [['ui.Item', 'A']]], 'properties of a state proxy'],
		['raw-object', [object('let ui', { Card: 'A' }), object('const other', { Card: 'B' }), value('let X', 'ui', '$state.raw')], '<X.Card />', [[['X', 'other']], [['other.Card', 'C']]], 'a property of a raw state binding: the property is no signal'],
		['blocks', [value('let Y', 'A', '$state'), value('let Z', 'B', '$state')], '{#each [Y, Z] as X}<X />{/each}{#snippet s(X)}<X />{/snippet}{@render s(Y)}{#if true}{@const X = Z}<X />{/if}{#await Y then X}<X />{/await}', [[['Y', 'C']], [['Z', 'A'], ['Y', 'B']]], 'the bindings of blocks and tags whose values change'],
		['tag', [value('let Y', 'A', '$state'), tag('X', 'derived', 'Y')], '{const X = $derived(Y)}<X />', [[['Y', 'B']]], 'a declaration tag with $derived'],
		// the assignment of the plain variable alone does not evaluate the expression; the change of the signal does, and then reads the variable
		['plain-root', [object('const one', { Card: 'A' }, true), object('const two', { Card: 'B' }, true), value('let ui', 'one')], '<ui.Card />', [[['ui', 'two']], [['one.Card', 'C']], [['two.Card', 'A']]], 'a property of a state proxy that a variable without a rune holds'],
		['plain-object', [object('let ui', { Card: 'A' }), object('const other', { Card: 'B' })], '<ui.Card />', [[['ui.Card', 'C']], [['ui', 'other']]], 'a property of an object without a rune: nothing that it reads is a signal']
	];
	for (const [key, decls, template, steps, what] of dynamic) add(`dynamic-${key}`, ['dynamic.reactive', 'name.evaluation'], `Component elements named by ${what} in runes mode`, decls, template, steps);
}

// ---- when an element is instantiated ------------------------------------------------------------
for (const [runes, mode, where] of MODES) {
	const statics = runes ? 'dynamic.static' : 'dynamic.legacy';
	const state = (/** @type {string} */ name, /** @type {string} */ text) => value(`let ${name}`, text, runes ? '$state' : undefined);
	const X = value('let X', 'A');
	/** @type {Array<[string, Decl[], string, Case['steps'], string]>} */
	const later = [
		['if', [X, state('show', 'false')], '<X />{#if show}<X />{/if}<X />', [[['X', 'B']], [['show', 'true']], [['X', 'C']], [['show', 'false']], [['show', 'true']], [['X', 'A'], ['show', 'false']], [['show', 'true'], ['X', 'B']]], 'a variable that is reassigned, before, inside and after an if block that is rendered later and again'],
		['else', [X, state('n', '1')], '{#if n === 1}<X />{:else if n === 2}<X /><X />{:else}<X />{/if}', [[['X', 'B']], [['n', '2']], [['X', 'C']], [['n', '3']], [['X', 'A']], [['n', '4']], [['n', '1']]], 'a variable that is reassigned, in the branches of an if block'],
		['key', [X, state('k', '1')], '{#key k}<X />{#each [1, 2] as i}<X />{/each}{/key}', [[['X', 'B']], [['k', '1']], [['k', '2']], [['X', 'C'], ['k', '3']]], 'a variable that is reassigned, in a key block whose key changes'],
		['nested', [X, state('show', 'false'), state('k', '1')], '{#if show}<X />{#key k}<X />{/key}{/if}', [[['X', 'B'], ['k', '2']], [['show', 'true']], [['X', 'C']], [['k', '3']], [['show', 'false']], [['X', 'A'], ['show', 'true']]], 'a variable that is reassigned, in a key block inside an if block'],
		['global', [global(`Later_${mode}`, 'A'), state('show', 'false')], `<Later_${mode} />{#if show}<Later_${mode} />{/if}`, [[[`Later_${mode}`, 'B']], [['show', 'true']], [[`Later_${mode}`, 'C']]], 'a property of the global object that is assigned']
	];
	for (const [key, decls, template, steps, what] of later) add(`instantiated-${key}-${mode}`, ['name.evaluation', statics, ...(key === 'global' ? ['name.unresolved'] : [])], `Component elements named by ${what}, show the component that the name denotes when they are instantiated ${where}`, decls, template, steps, { runes });
}
add('instantiated-dotted-legacy', ['name.evaluation', 'name.dotted', 'dynamic.legacy'], 'A dotted component name in an if block that is rendered later is evaluated when the element is instantiated, and not again, in legacy mode', [object('let ui', { Card: 'A' }), object('let other', { Card: 'C' }), value('let show', 'false')], '<ui.Card />{#if show}<ui.Card />{/if}', [[['ui.Card', 'B']], [['show', 'true']], [['ui', 'other']], [['show', 'false']], [['show', 'true']]], { runes: false });
add('instantiated-dynamic', ['name.evaluation', 'dynamic.reactive'], 'Dynamic component elements in an if block and a key block that are created later show the component of their name then, and follow it', [value('let X', 'A', '$state'), object('const ui', { Card: 'A' }, true), value('let show', 'false', '$state'), value('let k', '1', '$state')], '{#if show}<X /><ui.Card />{/if}{#key k}<X />{/key}', [[['X', 'B'], ['ui.Card', 'C']], [['show', 'true']], [['X', 'C'], ['ui.Card', 'null']], [['show', 'false'], ['X', 'A'], ['ui.Card', 'B']], [['k', '2'], ['X', 'B']], [['show', 'true']]]);
add('instantiated-dynamic-plain', ['name.evaluation', 'dynamic.reactive'], 'A dynamic component element that is created again reads a variable without a rune again', [object('let ui', { Card: 'A' }), object('const other', { Card: 'B' }), value('let k', '1', '$state')], '<ui.Card />{#key k}<ui.Card />{/key}', [[['ui', 'other']], [['k', '2']], [['ui.Card', 'C']], [['k', '3']]]);

// ---- the source texts --------------------------------------------------------------------------
/** @param {Case} c */
function source(c) {
	const named = new Set(c.decls.filter((d) => d.entry.kind === 'component').map((d) => d.entry.name));
	const imports = COMPONENTS.filter((n) => !named.has(n)).map((n) => component(n, n));
	const all = [...imports, ...c.decls];
	const steps = c.steps.map((s) => `() => { ${s.map(([t, v]) => `${t} = ${v};`).join(' ')} }`);
	const lines = all.map((d) => d.code).filter(Boolean);
	if (steps.length) lines.push(`const steps = [\n\t\t${steps.join(',\n\t\t')}\n\t];`, 'const next = () => steps.shift()();');
	return {
		entries: all.map((d) => ({ text: '', props: [], proxy: false, isGlobal: false, ...d.entry })),
		text: `<script>\n${lines.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${steps.length ? '<button onclick={next}>next</button>\n' : ''}${c.template}\n`
	};
}
const FILES = Object.fromEntries(COMPONENTS.map((n) => [`${n}.svelte`, `<script>\n\tconsole.log('${n}');\n</script>\n\n<b>${n}</b>\n`]));

// ---- the model ---------------------------------------------------------------------------------
/** The code point offset of a UTF-16 offset. @param {string} text @param {number} at */
const cp = (text, at) => Array.from(text.slice(0, at)).length;

/** The spans of the names that declaration tags declare with a rune that makes them reactive. @param {string} text */
function reactiveTags(text) {
	/** @type {any[]} */
	const out = [];
	/** @param {any} x */
	const visit = (x) => {
		if (Array.isArray(x)) return x.forEach(visit);
		if (!x || typeof x !== 'object') return;
		if (x.type === 'DeclarationTag')
			for (const d of x.declaration.declarations)
				if (/^\$(state|state\.raw|derived|derived\.by)\(/.test(d.init ? text.slice(d.init.start, d.init.end) : '')) {
					if (d.id.type !== 'Identifier') throw new Error('unsupported declaration tag');
					out.push({ start: cp(text, d.id.start), stop: cp(text, d.id.end) });
				}
		Object.values(x).forEach(visit);
	};
	visit(parse(text, { modern: true }).fragment);
	return out;
}

/** The snippet blocks in a template, by position. @param {any} x @param {Map<number, any>} out */
function snippetBlocks(x, out = new Map()) {
	if (Array.isArray(x)) for (const y of x) snippetBlocks(y, out);
	else if (x && typeof x === 'object') {
		if (x.snippetBlock) out.set(x.snippetBlock.b.span.start, x.snippetBlock.b);
		for (const y of Object.values(x)) snippetBlocks(y, out);
	}
	return out;
}

/**
 * The answers of convert.js, also at the spans of the parameters of snippet blocks in the abstract
 * syntax of the model, which include the parentheses.
 * @param {any} input @param {any} component
 */
function parameterAnswers(input, component) {
	const theirs = snippetBlocks(input.component.fragment);
	const added = { fragments: /** @type {any[]} */ ([]), bound: /** @type {any[]} */ ([]) };
	for (const [at, b] of snippetBlocks(component.fragment)) {
		const { span } = b.parameters;
		const from = theirs.get(at).parameters.span;
		if (from.start === span.start && from.stop === span.stop) continue;
		const move = (/** @type {any[]} */ xs) => xs.filter((x) => x.kind === 'parameters' && x.span.start === from.start && x.span.stop === from.stop).map((x) => ({ ...x, span }));
		added.fragments.push(...move(input.syntax.fragments));
		added.bound.push(...move(input.static.bound));
	}
	return {
		...input,
		syntax: { ...input.syntax, fragments: [...input.syntax.fragments, ...added.fragments] },
		static: { ...input.static, bound: [...input.static.bound, ...added.bound] }
	};
}

const sources = cases.map(source);
const other = cases.map((c, k) => ({
	...convert(sources[k].text, { runes: c.runes }),
	reactive: reactiveTags(sources[k].text),
	entries: sources[k].entries,
	steps: c.steps
}));
const parsed = await runAst(
	cases.map((_, k) => astItem(sources[k].text, { fragments: other[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
const own = parsed.map((/** @type {any} */ p, /** @type {number} */ k) => {
	if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
	return { ...parameterAnswers(other[k], p.component), component: p.component };
});
/** @param {any[]} xs */
const model = (xs) => JSON.parse(execFileSync(BIN, ['component-names'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const [outs, outsOther] = [model(own), model(other)];

// ---- the files ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const o = outs[k];
	if (o.error) throw new Error(`${c.name}: ${o.error}`);
	if (JSON.stringify(o) !== JSON.stringify(outsOther[k])) throw new Error(`${c.name}: ${JSON.stringify(o)} and ${JSON.stringify(outsOther[k])}`);
	/** @param {string} severity @returns {string[]} */
	const codes = (severity) => (o.diagnostics ?? []).filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code).sort();
	if (codes('error').length) throw new Error(`${c.name}: ${codes('error')}`);
	const options = `\tcompileOptions: ${JSON.stringify({ runes: c.runes })}`;
	const family = c.name.split('-')[0];
	stats[family] = (stats[family] ?? 0) + 1;
	/** @param {string} body */
	const testFile = (body) =>
		`// Generated by tools/lean-packages/15-components-03.js from the Lean model\n` +
		`// (formal/lean/SvelteRender, Annex D, \`component-names\`). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n` +
		`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
		`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`;
	for (const [f, text] of Object.entries(FILES)) files.set(`${c.name}/${f}`, text);

	if (c.warning) {
		const warnings = codes('warning');
		if (!warnings.includes('non_reactive_update')) throw new Error(`${c.name}: no warning`);
		files.set(`${c.name}/main.svelte`, sources[k].text);
		files.set(`${c.name}/test.js`, testFile(`\tkind: 'compile-warning',\n${options},\n\twarnings: ${JSON.stringify(warnings)}`));
		return;
	}
	if (o.throws !== undefined) {
		const [, error] = /^(\w+Error): /.exec(o.throws) ?? [];
		if (!error) throw new Error(`${c.name}: ${o.throws}`);
		files.set(`${c.name}/Case.svelte`, sources[k].text);
		files.set(`${c.name}/main.svelte`, `<script>\n\timport { mount } from 'svelte';\n\timport Case from './Case.svelte';\n\n\tfunction attempt() {\n\t\ttry {\n\t\t\tmount(Case, { target: document.createElement('div') });\n\t\t\tconsole.log('mounted');\n\t\t} catch (e) {\n\t\t\tconsole.log(e.name);\n\t\t}\n\t}\n</script>\n\n<button onclick={attempt}>mount</button>\n`);
		files.set(`${c.name}/test.js`, testFile(`\tkind: 'runtime',\n${options},\n\tmodes: ['client'],\n\ttest({ target, assert, logs }) {\n\t\ttarget.querySelector('button').click();\n\t\tassert.equal(logs.at(-1), '${error}');\n\t}`));
		return;
	}
	/** @type {Array<Array<{ component: string | null, insts: number, made: number }>>} */
	const views = o.views;
	for (const v of views) for (const s of v) if (s.component !== null && !COMPONENTS.includes(s.component)) throw new Error(`${c.name}: ${s.component}`);
	if (family === 'dynamic' ? !o.dynamic.every(Boolean) : ['static', 'legacy'].includes(family) && o.dynamic.every(Boolean)) throw new Error(`${c.name}: ${o.dynamic}`);
	const html = (/** @type {typeof views[0]} */ v) => (c.steps.length ? '<button>next</button>' : '') + v.map((s) => (s.component ? `<b>${s.component}</b>` : '')).join('');
	/** The components instantiated between two views; a fragment that is created again starts to count anew. @param {number} i */
	const created = (i) => views[i].flatMap((s, e) => (s.insts > (views[i - 1]?.[e].made === s.made ? views[i - 1][e].insts : 0) ? [s.component] : []));
	const body = [`\t\tassert.deepEqual(logs, ${JSON.stringify(created(0))});`];
	if (views.length > 1)
		body.push(
			`\t\tfor (const [html, created] of [\n${views.slice(1).map((v, i) => `\t\t\t${JSON.stringify([html(v), created(i + 1)])}`).join(',\n')}\n\t\t]) {`,
			`\t\t\tlogs.length = 0;\n\t\t\ttarget.querySelector('button').click();\n\t\t\tflushSync();\n\t\t\tassert.htmlEqual(target.innerHTML, html);\n\t\t\tassert.deepEqual(logs, created);\n\t\t}`
		);
	files.set(`${c.name}/main.svelte`, sources[k].text);
	files.set(`${c.name}/test.js`, testFile(`\tkind: 'runtime',\n${options},\n\thtml: ${JSON.stringify(html(views[0]))},\n\ttest({ target, assert, ${views.length > 1 ? 'flushSync, ' : ''}logs }) {\n${body.join('\n')}\n\t}`));
});

const names = cases.map((c) => c.name);
if (new Set(names).size !== names.length) throw new Error('two cases have the same name');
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
	console.log(`${NAME}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: names.length, ...stats }, null, 1));
}
