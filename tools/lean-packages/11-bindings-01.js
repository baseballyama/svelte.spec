#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-01) for the syntax of the bind
 * directive (sec-bind-directive-syntax) from the Lean model
 * (formal/lean/SvelteSyntax/Pkg11Bindings01.lean, formal/lean/SvelteStatic/Pkg11Bindings01.lean,
 * `svelte-model bind-syntax`):
 *
 * - run-*: components with bindings written in every way (white space, quotes, the shorthand,
 *   modifiers, TypeScript wrappers), on elements and on component elements. The test types a text
 *   into each control in turn and compares the values of all controls with the run of the model
 *   (`runBinds`) after each step;
 * - code-*: bindings that the early errors accept or reject, with and without modifiers, quotes and
 *   TypeScript wrappers. The outcome is that of `check` on the component that `construct` gives;
 *   code-*-scope-*: the shorthand and its longhand for a name of every kind, also with the warnings.
 *
 * The source text is matched by the grammar of the model: the input has the answers of the external
 * nonterminals (tools/lean-syntax/front.js) and the syntax oracle of tools/lean-check/convert.js,
 * with the name of a shorthand directive as an identifier reference, and with the parentheses of a
 * sequence expression in a TypeScript wrapper (`(get, set) as T`), which convert.js leaves out.
 *
 * The script fails if the model does not accept a source text, or if a case has two error codes.
 *
 * Usage: node tools/lean-packages/11-bindings-01.js [--check]
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { BIN, astItem } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '11-bindings-01';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const VALUE = 'bind.syntax.value';
const SHORTHAND = 'bind.syntax.shorthand';
const QUOTED = 'bind.syntax.quoted';
const MODIFIERS = 'bind.syntax.modifiers';
const ERASURE = 'bind.syntax.ts-erasure';

const CHILD = '<script>\n\tlet { value = $bindable(), text = $bindable() } = $props();\n</script>\n\n<input bind:value={() => text ?? value, (v) => (text === undefined ? (value = v) : (text = v))} />\n';

/** @typedef {{ name: string, source: string, options?: any, spec: string[], description: string, run?: boolean, child?: boolean, mask?: [string, string], warn?: boolean }} Case */
/** @type {Case[]} */
const cases = [];

// ---- runs --------------------------------------------------------------------------------------
/** The variables of the components, and the same state for the model (`BStore`). */
const vars = (/** @type {boolean} */ ts) =>
	`\tlet value${ts ? ': string | undefined' : ''} = $state('v');\n\tlet text${ts ? ': any' : ''} = $state('t');\n\tlet key = $state('a');\n\tlet obj${ts ? ': any' : ''} = $state({ a: 'oa', b: { c: 'obc' }, 'd e': 'ode', value: 'ov' });\n`;
const str = (/** @type {string} */ s) => ({ str: { s } });
const obj = (/** @type {number} */ n) => ({ obj: { n } });
const STATE = {
	vars: [['value', str('v')], ['text', str('t')], ['key', str('a')], ['obj', obj(1)]],
	props: [[[1, 'a'], str('oa')], [[1, 'b'], obj(2)], [[2, 'c'], str('obc')], [[1, 'd e'], str('ode')], [[1, 'value'], str('ov')]]
};
/** The plain bindings of every place, which show and assign the state. */
const PLACES = ['value', 'text', 'obj.a', 'obj.b.c', "obj['d e']", 'obj.value'];

/**
 * @param {string} name @param {string[]} directives @param {string[]} spec @param {string} description
 * @param {{ ts?: boolean, only?: 'input' | 'component' }} [o]
 */
function run(name, directives, spec, description, { ts = false, only } = {}) {
	for (const on of /** @type {const} */ (['input', 'component'])) {
		if (only && only !== on) continue;
		const child = on === 'component';
		const lines = directives.map((d) => (child ? `<Child ${d} />` : `<input ${d} />`));
		const source =
			`<script${ts ? ' lang="ts"' : ''}>\n${child ? "\timport Child from './Child.svelte';\n" : ''}${vars(ts)}</script>\n\n` +
			[...lines, ...PLACES.map((p) => `<input bind:value={${p}} />`)].join('\n') + '\n';
		cases.push({ name: `run-${name}-${on}`, source, spec, child, run: true, description: `${description}, on ${child ? 'components' : 'elements'}` });
	}
}

run('white-space', [
	'bind:value={value}', 'bind:value ={obj.a}', 'bind:value= {obj.b.c}', 'bind:value = {text}', 'bind:value={ value }',
	'bind:value\n\t=\n\t{\n\t\tobj.a\n\t}', 'bind:value\t=\t{\tobj.b.c\t}', 'bind:value\u00a0=\u2003{\u3000text\ufeff}', 'bind:value={obj .a}'
], [VALUE], 'White space before and after the equals sign and inside the braces of a bind directive');
run('expressions', [
	"bind:value={obj['a']}", 'bind:value={obj[key]}', "bind:value={ obj [ 'd e' ] }", 'bind:value={(value)}', 'bind:value={ ( obj.a ) }',
	'bind:value={(obj).a}', 'bind:value={(obj.b).c}', 'bind:value={obj.value}'
], [VALUE], 'Identifiers and member expressions, also in parentheses, as binding expressions');
run('shorthand', ['bind:value', 'bind:value={value}', 'bind:value '], [SHORTHAND], 'A bind directive without a value binds the identifier with the binding name');
run('shorthand-prop', ['bind:text', 'bind:text={text}', 'bind:text|m', 'bind:value'], [SHORTHAND], 'Bind directives without a value for two props of a component', { only: 'component' });
run('quoted', [
	'bind:value="{value}"', "bind:value='{value}'", 'bind:value="{ obj.a }"', "bind:value = '{\n\tobj.b.c\n}'", 'bind:value="{obj[key]}"',
	`bind:value="{obj['d e']}"`, `bind:value='{obj["d e"]}'`, 'bind:value={value}'
], [QUOTED], 'A quoted value that consists of one expression tag');
run('modifiers', [
	'bind:value|x={value}', 'bind:value|x|y={obj.a}', 'bind:value|once|trim|number="{obj.b.c}"', 'bind:value|x', 'bind:value|={text}',
	'bind:value||={value}', 'bind:value|x|x={obj.value}', "bind:value|preventDefault = { obj['d e'] }"
], [MODIFIERS], 'Modifiers of a bind directive');
run('ts', [
	'bind:value={value!}', 'bind:value={value as string}', 'bind:value={<string>value}', 'bind:value={value satisfies string | undefined}',
	'bind:value={obj.a as string}', 'bind:value={obj!.a}', 'bind:value={(obj as any).a}', 'bind:value={(<any>obj).b.c!}',
	'bind:value={((obj! as any).b satisfies any).c as string}', 'bind:value={obj[key as string]}', "bind:value={obj['d e' as string]}"
], [ERASURE], 'TypeScript wrappers around a binding expression and around its parts', { ts: true });
run('ts-forms', [
	'bind:value="{value!}"', 'bind:value|x={obj.a!}', 'bind:value|x|y = "{ (obj as any).b.c }"', 'bind:value={(value!)}', 'bind:value={(value as any)!}',
	'bind:value={((text))}', 'bind:value={value!!}', 'bind:value'
], [ERASURE, QUOTED, MODIFIERS], 'TypeScript wrappers in quoted values and with modifiers and parentheses', { ts: true });

// ---- codes -------------------------------------------------------------------------------------
/** Binding expressions with what they are. @type {Array<[string, string, string, any?]>} */
const EXPRESSIONS = [
	['identifier', 'value', 'an identifier'],
	['member', 'obj.a', 'a member expression'],
	['function', '() => value, (v) => (value = v)', 'a getter and a setter'],
	['unresolved', 'nothing', 'an identifier that does not resolve'],
	['unresolved-member', 'nothing.a', 'a member expression on an identifier that does not resolve'],
	['const', 'fixed', 'a constant'],
	['operator', "value + ''", 'an operator expression'],
	['call', 'String(value)', 'a call'],
	['call-member', 'Object(value).a', 'a member expression on a call'],
	['three', '() => value, (v) => (value = v), 1', 'a sequence expression with three operands'],
	['parens', '(() => value, (v) => (value = v))', 'a sequence expression in parentheses']
];
/** @param {string} markup @param {boolean} [ts] */
const page = (markup, ts) =>
	`<script${ts ? ' lang="ts"' : ''}>\n\timport Child from './Child.svelte';\n\tlet value${ts ? ': any' : ''} = $state('v');\n\tlet obj${ts ? ': any' : ''} = $state({ a: 'a' });\n\tconst fixed = 'f';\n</script>\n\n${markup}\n`;
/** @param {string} name @param {string} directive @param {string[]} spec @param {string} description @param {{ ts?: boolean, options?: any, mask?: [string, string] }} [o] */
function codes(name, directive, spec, description, { ts, options, mask } = {}) {
	for (const [on, tag] of [['input', 'input'], ['component', 'Child']])
		cases.push({ name: `code-${name}-${on}`, source: page(`<${tag} ${directive} />`, ts), options, mask, spec, child: true, description: `${description}, on ${on === 'input' ? 'an element' : 'a component'}` });
}
for (const [k, e, what] of EXPRESSIONS) {
	codes(`plain-${k}`, `bind:value={ ${e} }`, [VALUE], `A bind directive with ${what}`);
	codes(`quoted-${k}`, `bind:value="{${e}}"`, [QUOTED], `A bind directive with ${what} in a quoted value`);
	codes(`modifiers-${k}`, `bind:value|x|y={${e}}`, [MODIFIERS], `A bind directive with modifiers and ${what}`);
}
for (const [k, markup, what] of [
	['this', '<div bind:this|x|y={value}></div>', '`bind:this`'],
	['checked', '<input type="checkbox" bind:checked|x={value} />', '`bind:checked`'],
	['group', '<input type="radio" value="a" bind:group|x={value} />', '`bind:group`'],
	['window', '<svelte:window bind:innerWidth|x={value} />', '`bind:innerWidth` of the window'],
	['each', '{#each [1] as item}{#if item}<input bind:value|x={item} />{/if}{/each}', 'an each item inside blocks']
])
	cases.push({ name: `code-modifiers-on-${k}`, source: page(markup), child: true, options: { runes: true }, spec: [MODIFIERS], description: `Modifiers of a bind directive: ${what}` });
// the parser of the reference rejects these; the oracle reads the text with `mask` applied, which has
// the same positions
codes('modifiers-missing-name', 'bind:|x={value}', [MODIFIERS, 'bind.early.missing-name'], 'A bind directive with a modifier and an empty binding name', { mask: ['bind:|x', 'bind:xx'] });
codes('modifiers-text', 'bind:value|x="a"', [MODIFIERS, 'bind.early.text-value'], 'A bind directive with a modifier and a text value', { mask: ['bind:value|x', 'data:value|x'] });
codes('modifiers-duplicate', 'bind:value|x={value} bind:value|y={obj.a}', [MODIFIERS, 'bind.early.duplicate'], 'Two bind directives with the same binding name and other modifiers', { mask: ['bind:value|y', 'bind:valux|y'] });
codes('modifiers-duplicate-attribute', 'value="a" bind:value|x={value}', [MODIFIERS, 'bind.early.duplicate'], 'An attribute and a bind directive with the same name and a modifier', { mask: ['value="a"', 'valux="a"'] });
codes('quoted-text-after', 'bind:value="{value}a"', [QUOTED, 'bind.early.text-value'], 'A quoted value with text after the expression tag', { mask: ['bind:', 'data:'] });
codes('quoted-text-before', 'bind:value=" {value}"', [QUOTED, 'bind.early.text-value'], 'A quoted value with white space before the expression tag', { mask: ['bind:', 'data:'] });
for (const [k, script, what] of [
	['undeclared', '', 'is not declared'],
	['const', "\tconst value = 'v';\n", 'is a constant'],
	['let', "\tlet value = $state('v');\n", 'is a state variable']
])
	for (const [f, d] of [['shorthand', 'bind:value'], ['longhand', 'bind:value={value}'], ['shorthand-modifiers', 'bind:value|x']])
		cases.push({
			name: `code-${f}-${k}`, source: `<script>\n${script}</script>\n\n<input ${d} />\n`, options: { runes: true },
			spec: f === 'shorthand-modifiers' ? [SHORTHAND, MODIFIERS] : [SHORTHAND], description: `\`${d}\` where the binding name ${what}`
		});
// the shorthand in every kind of scope: the errors and the warnings of `bind:x`, `bind:x|m` and
// `bind:x={x}` are the same (`check_shorthand`)
const RUNES = { runes: true };
const LEGACY = { runes: false };
/** What the name is, the options, the script, the name, and the text before and after the element.
 * @type {Array<[string, string, any, string, string, string?, string?]>} */
const SCOPES = [
	['plain', 'is a variable without a rune, which only the binding reads and assigns', RUNES, "\tlet plain = 'p';\n", 'plain'],
	['plain-legacy', 'is a variable, in legacy mode', LEGACY, "\tlet plain = 'p';\n", 'plain'],
	['store', 'is a store subscription', RUNES, "\timport { writable } from 'svelte/store';\n\tconst store = writable('s');\n", '$store'],
	['import', 'is an import', RUNES, "\timport imported from './Child.svelte';\n", 'imported'],
	['prop', 'is a prop', RUNES, '\tlet { prop = $bindable() } = $props();\n', 'prop'],
	['props-id', 'is the variable of `$props.id()`', RUNES, '\tlet id = $props.id();\n', 'id'],
	['unresolved-dollar', 'starts with `$` and names no store', RUNES, '', '$nope'],
	['each-item', 'is an each item', RUNES, '', 'item', '{#each [1] as item}', '{/each}'],
	['each-item-legacy', 'is an each item, in legacy mode', LEGACY, '', 'item', '{#each [1] as item}', '{/each}'],
	['each-index', 'is an each index', RUNES, '', 'index', '{#each [1] as item, index}{item}', '{/each}'],
	['snippet-parameter', 'is a snippet parameter', RUNES, '', 'parameter', '{#snippet s(parameter)}', '{/snippet}'],
	['const-tag', 'is declared by a const tag', RUNES, '', 'constant', '{#if true}{@const constant = 1}', '{/if}'],
	['then-value', 'is the value of a then clause', RUNES, '', 'result', '{#await 1 then result}', '{/await}']
];
for (const [k, what, options, script, name, before = '', after = ''] of SCOPES)
	for (const [f, d, spec] of /** @type {Array<[string, string, string[]]>} */ ([
		['shorthand', `bind:${name}`, [SHORTHAND]], ['longhand', `bind:${name}={${name}}`, [SHORTHAND]], ['shorthand-modifiers', `bind:${name}|x`, [SHORTHAND, MODIFIERS]]
	]))
		cases.push({
			name: `code-${f}-scope-${k}`, source: `<script>\n\timport Child from './Child.svelte';\n${script}</script>\n\n${before}<Child ${d} />${after}\n`,
			options, child: true, warn: true, spec, description: `\`${d}\` where the binding name ${what}`
		});
/** Wrapped expressions. @type {Array<[string, string, string, any?]>} */
const WRAPPED = [
	['as', 'value as string', 'an identifier with a type assertion'],
	['nested', '((value! as any) satisfies any)!', 'an identifier in nested wrappers'],
	['unresolved', 'nothing!', 'an identifier that does not resolve, with a non-null assertion'],
	['const', 'fixed as any', 'a constant with a type assertion'],
	['operator', "(value + '') as any", 'an operator expression with a type assertion'],
	['call', 'String(value)!', 'a call with a non-null assertion'],
	['call-member', '(Object(value) as any).a', 'a member expression on a call with a type assertion'],
	['optional', '(obj as any)?.a', 'an optional chain on a type assertion'],
	['operands', '(() => value) as any, ((v) => (value = v)) satisfies any', 'a function binding whose operands have wrappers'],
	['three', '(() => value)!, ((v) => (value = v))!, 1 as any', 'three operands with wrappers'],
	['parens', '((() => value)!, ((v) => (value = v))!)', 'operands with wrappers in parentheses'],
	['sequence', '(() => value, (v) => (value = v)) as any', 'a type assertion around a sequence expression in parentheses'],
	['sequence-nested', '((() => value, (v) => (value = v))!) as any', 'nested wrappers around a sequence expression in parentheses']
];
for (const [k, e, what] of WRAPPED) codes(`ts-${k}`, `bind:value={${e}}`, [ERASURE], `A bind directive with ${what}`, { ts: true });
for (const [k, e, what] of [
	['await-setter', '() => value, (async (v) => { value = await v; }) as any', 'an async arrow setter with an await and a type assertion'],
	['await-setter-plain', '() => value, async (v) => { value = await v; }', 'an async arrow setter with an await']
])
	codes(`ts-${k}`, `bind:value={${e}}`, [ERASURE, 'bind.early.await'], `A bind directive with ${what}`, { ts: true, options: { experimental: { async: true } } });
for (const [k, block] of [
	['each-item', '{#each [1] as item}<input bind:value={item as any} />{/each}'],
	['snippet-parameter', '{#snippet s(p)}<input bind:value={p!} />{/snippet}'],
	['snippet-parameter-group', '{#snippet s(p)}<input type="radio" value="a" bind:group={(p as any).x} />{/snippet}'],
	['group-function', '<input type="radio" value="a" bind:group={(() => value)!, (() => {})!} />']
])
	cases.push({ name: `code-ts-${k}`, source: page(block, true), child: true, spec: [ERASURE], description: `A wrapped binding expression: ${k.replaceAll('-', ' ')}` });

// ---- the model ---------------------------------------------------------------------------------
/** @param {Case} c */
function input(c) {
	const conv = convert(c.mask ? c.source.replace(...c.mask) : c.source, c.options ?? {});
	const front = astItem(c.source, {
		fragments: conv.component.scripts.map((s) => ({ ...s.content, shape: 'other', declarations: [], references: [], topLevelAwait: false, topLevel: s.body }))
	});
	// the names of the shorthand directives, read as identifier references
	const names = [...c.source.matchAll(/bind:([\w$]+)(?:\|[^\s=/>]*)?(?!\s*=)(?=[\s/>])/g)].map((m) => {
		const start = [...c.source.slice(0, m.index + 5)].length;
		const span = { start, stop: start + m[1].length };
		return {
			kind: 'expression', span, shape: { identifier: { name: m[1] } }, declarations: [],
			references: [{ name: m[1], span, role: 'read', depth: 0, inNonArrowFunction: false }], topLevelAwait: false, topLevel: []
		};
	});
	const cps = [...c.source];
	/** The parenthesized expression around the expression at `e` (no comments between). @param {any} e */
	const parenthesized = (e) => {
		let start = e.span.start - 1;
		let stop = e.span.stop;
		while (/\s/.test(cps[start])) start--;
		while (/\s/.test(cps[stop])) stop++;
		if (cps[start] !== '(' || cps[stop] !== ')') throw new Error(`${c.name}: no parentheses around ${e.text}`);
		return { kind: 'expression', span: { start, stop: stop + 1 }, text: cps.slice(start, stop + 1).join('') };
	};
	const at = (/** @type {any} */ e) => conv.syntax.fragments.find((f) => f.kind === e.kind && f.span.start === e.span.start && f.span.stop === e.span.stop);
	/** @type {any[]} */
	const parens = [];
	const fragments = conv.syntax.fragments.map((f) => {
		const e = f.shape?.tsWrapper?.expr;
		if (!e || !at(e)?.shape?.sequence) return f;
		const p = parenthesized(e);
		parens.push({ ...at(e), kind: p.kind, span: p.span, shape: { paren: { expr: e } } });
		return { ...f, shape: { tsWrapper: { expr: p } } };
	});
	// the parameter list of a snippet block has its parentheses in the abstract syntax of `construct`
	const parameters = conv.static.bound
		.filter((b) => b.kind !== 'expression' && cps[b.span.start - 1] === '(' && cps[b.span.stop] === ')')
		.map((b) => ({ ...b, span: { start: b.span.start - 1, stop: b.span.stop + 1 } }));
	const directives = c.source.match(/\bbind:/g)?.length ?? 0;
	return {
		front,
		syntax: { ...conv.syntax, fragments: [...fragments, ...parens, ...names] },
		static: { ...conv.static, bound: [...conv.static.bound, ...parameters] },
		options: conv.options,
		...(c.run ? { state: STATE, program: Array.from({ length: directives }, (_, i) => [i, str(`x${i}`)]) } : {})
	};
}
const outs = JSON.parse(
	execFileSync(BIN, ['bind-syntax'], { input: JSON.stringify(cases.map(input)), encoding: 'utf8', maxBuffer: 1 << 29 })
);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const HEAD =
	`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the syntax of the bind directive\n` +
	`// (formal/lean/SvelteStatic/Pkg11Bindings01.lean, Annex D, \`bind-syntax\`). Do not edit: regenerate.\n` +
	`import { defineTest } from '#harness';\n\n`;
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || !r.ok) throw new Error(`${c.name}: ${r.error ?? 'the grammar does not match the source text'}`);
	const errors = [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const options = c.options ? `\tcompileOptions: ${JSON.stringify(c.options)},\n` : '';
	let result;
	if (c.run) {
		if (errors.length) throw new Error(`${c.name}: ${errors}`);
		const runs = r.runs.map((/** @type {any[]} */ vs) => vs.map((v) => {
			if (typeof v?.str?.s !== 'string') throw new Error(`${c.name}: a value outside the model: ${JSON.stringify(r.runs)}`);
			return v.str.s;
		}));
		stats.runtime = (stats.runtime ?? 0) + 1;
		result =
			`\tkind: 'runtime',\n\n\ttest({ target, assert, flushSync }) {\n` +
			`\t\tconst inputs = target.querySelectorAll('input');\n` +
			`\t\tconst values = () => [...inputs].map((i) => i.value);\n` +
			`\t\t// the values that the bindings read at the start and after a text is typed into each control\n` +
			`\t\tconst runs = [\n${runs.map((/** @type {string[]} */ v) => `\t\t\t${JSON.stringify(v)}`).join(',\n')}\n\t\t];\n` +
			`\t\tassert.deepEqual(values(), runs[0]);\n` +
			`\t\tinputs.forEach((input, i) => {\n\t\t\tinput.value = \`x\${i}\`;\n` +
			`\t\t\tinput.dispatchEvent(new window.Event('input', { bubbles: true }));\n\t\t\tflushSync();\n` +
			`\t\t\tassert.deepEqual(values(), runs[i + 1]);\n\t\t});\n\t}\n`;
	} else {
		const outcome = errors[0] ?? 'compile';
		stats[outcome] = (stats[outcome] ?? 0) + 1;
		const warnings = r.diagnostics.map((/** @type {any} */ d) => d.code).sort();
		if (c.warn && !errors.length) for (const w of warnings) stats[w] = (stats[w] ?? 0) + 1;
		if (c.warn && !errors.length) result = `\tkind: 'compile${warnings.length ? '-warning' : ''}',\n${options}\twarnings: ${JSON.stringify(warnings)}\n`;
		else result = errors.length ? `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n` : `\tkind: 'compile'${options ? ',\n' + options.replace(/,\n$/, '') : ''}\n`;
	}
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.child) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${result}});\n`
	);
});

// ---- the files ---------------------------------------------------------------------------------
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
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
