#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-02) for the early errors of
 * component elements (sec-component-elements-early-errors) from the Lean model of the static
 * semantics (formal/lean/SvelteStatic, `svelte-model check`, the function that the theorems of
 * Pkg15Components02.lean are about):
 *
 * - directive-*: every kind of directive, and every item that is allowed, on a component,
 *   `svelte:component` and `svelte:self`, in runes mode and in legacy mode
 *   (component.directive.invalid);
 * - modifiers-*: lists of modifiers of `on:` on the same elements in both modes
 *   (component.on.modifiers);
 * - sequence-*: forms of attribute values on a component in both modes, with the mode set by the
 *   `runes` option or determined by a rune, and on `svelte:component` and `svelte:self`, whose
 *   attributes are those of a component element (component.attr.sequence-expression);
 * - this-*: attributes named `this`: the first one of `svelte:component` and `svelte:element` is
 *   not one of these attributes (`IsThis`), every other one is;
 * - attach-*: forms of attach tags on the same elements in both modes, and on a regular element
 *   and `svelte:element` (component.attr.sequence-expression.attach);
 * - place-*: one item for each of the four codes on a component element at each kind of place in
 *   the template (`InTemplate`).
 *
 * The component of the input of `check` is the abstract syntax that the model constructs from its
 * own parse of the source text (`svelte-model ast`); the answers of the JavaScript oracles come
 * from tools/lean-check/convert.js. The abstract syntax of convert.js must give the same codes,
 * otherwise the script fails. The expected outcome is what `check` reports.
 *
 * Not generated: an unparenthesized sequence expression after a comment that contains `(`, which
 * the reference accepts, and a parenthesized one with a comment that contains `{` inside the
 * parentheses, which the reference rejects (defects of the reference, reported by the package).
 *
 * The script also checks, on the abstract syntax of every test, the hypotheses about spans of the
 * theorems: `DistinctItems`, and `NoClassNameAt` for the span of every item.
 *
 *   node tools/lean-packages/15-components-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-15-components-02');
const check = process.argv.includes('--check');

const DIRECTIVE = 'component.directive.invalid';
const MODIFIERS = 'component.on.modifiers';
const SEQUENCE = 'component.attr.sequence-expression';
const ATTACH = 'component.attr.sequence-expression.attach';

/** The child component: it accepts any props, and `value` can be bound. */
const CHILD = `<script>
	let { value = $bindable(), children, ...rest } = $props();
</script>

<p>{Object.keys(rest).length}</p>
{@render children?.()}
`;

/** @typedef {{ name: string, template: string, options: any, script?: string, lang?: string, spec: string[], description: string, probe?: string }} Case */
/** @type {Case[]} */
const cases = [];

const MODES = /** @type {const} */ ([
	['runes', { runes: true }, 'in runes mode'],
	['legacy', { runes: false }, 'in legacy mode']
]);

/**
 * The elements of the rules: how each is written, and the requirements that apply a rule to it.
 * @type {Array<{ key: string, what: string, write: (item: string) => string, spec: (id: string, item: string) => string[] }>}
 */
const ELEMENTS = [
	{ key: 'component', what: 'a component element', write: (item) => `<Child ${item} />`, spec: (id) => [id] },
	{
		key: 'svelte-component',
		what: 'svelte:component',
		write: (item) => `<svelte:component this={Child} ${item} />`,
		spec: (id) =>
			id === DIRECTIVE
				? ['legacy.svelte-component.early.directive']
				: id === MODIFIERS
					? ['legacy.on.early.component-modifier']
					: id === ATTACH
						? ['attach.component.sequence']
						: [id]
	},
	{
		key: 'svelte-self',
		what: 'svelte:self',
		write: (item) => `{#if c}<svelte:self ${item} />{/if}`,
		// "A `svelte:self` element is a component element" (sec-legacy-svelte-self)
		spec: (id, item) =>
			id === MODIFIERS ? [id, 'legacy.on.early.component-modifier'] : /^(transition|in|out):/.test(item) ? [id, 'transition.component'] : [id]
	}
];

// ---- component.directive.invalid ---------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const items = [
		['class', 'class:active', 'a class: directive without a value'],
		['class-value', 'class:active={c}', 'a class: directive with a value'],
		['style', 'style:color="red"', 'a style: directive'],
		['use', 'use:act', 'a use: directive'],
		['use-value', 'use:act={a}', 'a use: directive with a parameter'],
		['transition', 'transition:trans', 'a transition: directive'],
		['transition-local', 'transition:trans|local', 'a transition: directive with a modifier'],
		['in', 'in:trans', 'an in: directive'],
		['out', 'out:trans={{ duration: 1 }}', 'an out: directive'],
		['animate', 'animate:trans', 'an animate: directive'],
		['bind', 'bind:value={v}', 'a bind: directive'],
		['bind-this', 'bind:this={r}', 'a bind:this directive'],
		['on', 'on:click={f}', 'an on: directive'],
		['on-forward', 'on:click', 'an on: directive without a value'],
		['let', 'let:item', 'a let: directive'],
		['attribute', 'title="t"', 'an attribute'],
		['attribute-class', 'class="a" style="color: red"', 'the attributes class and style'],
		['attribute-names', 'use={a} transition={a} in={a} out={a} animate={a}', 'attributes named like the directives'],
		['spread', '{...rest}', 'a spread attribute'],
		['attach', '{@attach act}', 'an attach tag'],
		['after-allowed', 'title="t" {...rest} bind:value={v} on:click={f} {@attach act} use:act', 'a use: directive after allowed items']
	];
	for (const el of ELEMENTS) {
		for (const [key, item, what] of items) {
			const spec = el.spec(DIRECTIVE, item);
			for (const [mode, options, where] of MODES)
				cases.push({ name: `directive-${el.key}-${key}-${mode}`, template: el.write(item), options, spec, description: `${what} on ${el.what} ${where}` });
		}
	}
}

// ---- component.on.modifiers --------------------------------------------------------------------
{
	/** @type {Array<[string, string]>} */
	const lists = [
		['none', ''],
		['once', '|once'],
		['prevent-default', '|preventDefault'],
		['capture', '|capture'],
		['case', '|Once'],
		['unknown', '|foo'],
		['once-once', '|once|once'],
		['once-self', '|once|self'],
		['self-once', '|self|once'],
		['three', '|once|once|once']
	];
	for (const el of ELEMENTS)
		for (const [key, mods] of lists)
			for (const [mode, options, where] of MODES)
				cases.push({
					name: `modifiers-${el.key}-${key}-${mode}`,
					template: el.write(`on:click${mods}={f}`),
					options,
					spec: el.spec(MODIFIERS, ''),
					description: `on:click${mods} on ${el.what} ${where}`
				});
	for (const [mode, options, where] of MODES)
		cases.push({
			name: `modifiers-component-forwarded-${mode}`,
			template: '<Child on:click|self />',
			options,
			spec: [MODIFIERS],
			description: `on:click|self without a handler on a component element ${where}`
		});
}

// ---- component.attr.sequence-expression --------------------------------------------------------
{
	/** @type {Array<[string, string, string, string?]>} */
	const values = [
		['unquoted', 'x={a, b}', 'an unquoted sequence expression'],
		['three', 'x={a, b, c}', 'a sequence expression of three operands'],
		['double', 'x="{a, b}"', 'a sequence expression in double quotes'],
		['single', "x='{a, b}'", 'a sequence expression in single quotes'],
		['paren', 'x={(a, b)}', 'a parenthesized sequence expression'],
		['paren-quoted', 'x="{(a, b)}"', 'a parenthesized sequence expression in quotes'],
		['paren-twice', 'x={((a, b))}', 'a sequence expression in two pairs of parentheses'],
		['paren-operand', 'x={(a), b}', 'a sequence expression whose first operand is parenthesized'],
		['paren-both', 'x={(a, b), (b, a)}', 'a sequence expression whose operands are parenthesized sequence expressions'],
		['arguments', 'x={f(a, b)}', 'a call with two arguments'],
		['array', 'x={[a, b]}', 'an array of two elements'],
		['expression', 'x={a}', 'one expression'],
		['shorthand', '{a}', 'the shorthand'],
		['boolean', 'x', 'no value'],
		['text', 'x=ab', 'an unquoted text'],
		['text-expression', 'x=q{a}', 'an unquoted text and an expression'],
		['expression-text', 'x={a}q', 'an unquoted expression and a text'],
		['expressions', 'x={a}{b}', 'two unquoted expressions'],
		['text-sequence', 'x=q{a, b}', 'an unquoted text and a sequence expression'],
		['quoted-chunks', 'x="q{a}"', 'a text and an expression in quotes'],
		['quoted-expressions', 'x="{a}{b}"', 'two expressions in quotes'],
		['quoted-text-sequence', 'x="q{a, b}"', 'a text and a sequence expression in quotes'],
		['custom-property', '--x={a, b}', 'a sequence expression for a CSS custom property'],
		['handler', 'onclick={f, f}', 'a sequence expression for an attribute named onclick'],
		['second', 'y={a} x={a, b}', 'a sequence expression for the second attribute'],
		['typescript', 'x={(a, b) as any}', 'a parenthesized sequence expression with a type assertion', 'ts']
	];
	for (const [key, item, what, lang] of values) {
		const base = { template: ELEMENTS[0].write(item), lang, spec: [SEQUENCE] };
		for (const [mode, options, where] of MODES)
			cases.push({ ...base, name: `sequence-${key}-${mode}`, options, description: `An attribute with ${what} on a component element ${where}` });
	}
	const forms = ['unquoted', 'double', 'paren', 'paren-quoted', 'expression', 'text-expression', 'text-sequence', 'quoted-chunks', 'quoted-text-sequence'];
	for (const el of ELEMENTS.slice(1))
		for (const [key, item, what] of values.filter((v) => forms.includes(v[0])))
			for (const [mode, options, where] of MODES)
				cases.push({ name: `sequence-${el.key}-${key}-${mode}`, template: el.write(item), options, spec: el.spec(SEQUENCE, item), description: `An attribute with ${what} on ${el.what} ${where}` });
	for (const [key, item, what] of [values[0], values[2], values[15]]) {
		const base = { template: ELEMENTS[0].write(item), options: {}, spec: [SEQUENCE] };
		cases.push({ ...base, name: `sequence-${key}-rune`, script: 'let s = $state(0);', description: `An attribute with ${what} on a component element, in runes mode because of a rune` });
		cases.push({ ...base, name: `sequence-${key}-unmarked`, script: 'export let s = 0;', description: `An attribute with ${what} on a component element, in a component without runes` });
	}
}

// A class expression whose name starts with `$`, in a legacy component, for `NoClassNameAt`. It is
// not written as a test: the reference accepts the name (sec-annex-f-class-expression).
cases.push({ probe: 'dollar_prefix_invalid', name: 'sequence-class-name-legacy', template: '<Child x={class $k {}, b} />', options: { runes: false }, spec: [SEQUENCE], description: 'An attribute with a sequence expression that contains a class expression named $k on a component element in legacy mode' });

// ---- attributes named `this` --------------------------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const templates = [
		['component', '<Child this={a, b} />', 'an attribute named this with a sequence expression on a component element'],
		['component-chunks', '<Child this=q{a} />', 'an attribute named this with an unquoted value of two chunks on a component element'],
		['svelte-self', '{#if c}<svelte:self this={a, b} />{/if}', 'an attribute named this with a sequence expression on svelte:self'],
		['svelte-component', '<svelte:component this={a, Child} />', 'a sequence expression as the component expression of svelte:component'],
		['svelte-component-quoted', '<svelte:component this="{a, Child}" />', 'a quoted sequence expression as the component expression of svelte:component'],
		['svelte-component-second', '<svelte:component this={Child} this={a, b} />', 'a second attribute named this with a sequence expression on svelte:component'],
		['svelte-component-second-chunks', '<svelte:component this={Child} this=q{a} />', 'a second attribute named this with an unquoted value of two chunks on svelte:component']
	];
	for (const [key, template, what] of templates)
		for (const [mode, options, where] of MODES) cases.push({ name: `this-${key}-${mode}`, template, options, spec: [SEQUENCE], description: `${what} ${where}` });
	/** @type {Array<[string, string, string]>} */
	const elements = [
		['sequence', '<svelte:element this={a, b} />', 'a sequence expression as the tag expression of svelte:element'],
		['chunks', '<svelte:element this=q{a} />', 'an unquoted value of two chunks for the this attribute of svelte:element'],
		['second', '<svelte:element this={a} this={a, b} />', 'a second attribute named this with a sequence expression on svelte:element'],
		['second-chunks', '<svelte:element this={a} this=q{a} />', 'a second attribute named this with an unquoted value of two chunks on svelte:element']
	];
	for (const [key, template, what] of elements)
		for (const [mode, options, where] of MODES)
			cases.push({ name: `this-svelte-element-${key}-${mode}`, template, options, spec: [key.endsWith('chunks') ? 'attr.unquoted-sequence' : 'attr.sequence-expression'], description: `${what} ${where}` });
}

// ---- component.attr.sequence-expression.attach -------------------------------------------------
{
	/** @type {Array<[string, string, string]>} */
	const tags = [
		['sequence', '{@attach act, act}', 'a sequence expression'],
		['paren-operand', '{@attach (act), act}', 'a sequence expression whose first operand is parenthesized'],
		['paren', '{@attach (act, act)}', 'a parenthesized sequence expression'],
		['identifier', '{@attach act}', 'an identifier'],
		['arguments', '{@attach f(act, act)}', 'a call with two arguments'],
		['second', '{@attach act} {@attach act, act}', 'a sequence expression after another attach tag']
	];
	for (const el of ELEMENTS) {
		for (const [key, item, what] of tags) {
			const spec = el.spec(ATTACH, item);
			for (const [mode, options, where] of MODES)
				cases.push({ name: `attach-${el.key}-${key}-${mode}`, template: el.write(item), options, spec, description: `An attach tag with ${what} on ${el.what} ${where}` });
		}
	}
	for (const [mode, options, where] of MODES) {
		cases.push({
			name: `attach-element-sequence-${mode}`,
			template: '<div {@attach act, act}></div>',
			options,
			spec: mode === 'legacy' ? [ATTACH, 'attach.element.sequence'] : ['attach.element.sequence'],
			description: `An attach tag with a sequence expression on a regular element ${where}`
		});
		cases.push({
			name: `attach-svelte-element-sequence-${mode}`,
			template: '<svelte:element this={a} {@attach act, act} />',
			options,
			spec: ['attach.element.sequence'],
			description: `An attach tag with a sequence expression on svelte:element ${where}`
		});
	}
}

// ---- every place in the template ---------------------------------------------------------------
{
	/** @type {Array<[string, (el: string) => string]>} */
	const places = [
		['element', (el) => `<div><span>${el}</span></div>`],
		['component', (el) => `<Child>${el}</Child>`],
		['if', (el) => `{#if c}${el}{/if}`],
		['else-if', (el) => `{#if c}a{:else if a}${el}{/if}`],
		['else', (el) => `{#if c}a{:else}${el}{/if}`],
		['each', (el) => `{#each [a] as i}${el}{/each}`],
		['each-else', (el) => `{#each [a] as i}{i}{:else}${el}{/each}`],
		['await', (el) => `{#await a}${el}{:then i}{i}{/await}`],
		['then', (el) => `{#await a then i}${el}{/await}`],
		['catch', (el) => `{#await a}a{:catch i}${el}{/await}`],
		['key', (el) => `{#key a}${el}{/key}`],
		['snippet', (el) => `{#snippet s()}${el}{/snippet}`],
		['boundary', (el) => `<svelte:boundary>${el}</svelte:boundary>`],
		['svelte-element', (el) => `<svelte:element this={'div'}>${el}</svelte:element>`],
		['after-comment', (el) => `<!-- svelte-ignore component_invalid_directive -->\n${el}`]
	];
	/** @type {Array<[string, string, string]>} */
	const items = [
		['directive', 'use:act', DIRECTIVE],
		['modifiers', 'on:click|self={f}', MODIFIERS],
		['sequence', 'x={a, b}', SEQUENCE],
		['chunks', 'x={a}{b}', SEQUENCE],
		['attach', '{@attach act, act}', ATTACH]
	];
	for (const [place, write] of places)
		for (const [key, item, id] of items)
			cases.push({
				name: `place-${place}-${key}`,
				template: write(ELEMENTS[0].write(item)),
				options: { runes: true },
				spec: [id],
				description: `${item} on a component element in the place "${place}"`
			});
}

/** @param {Case} c */
function source(c) {
	return `<script${c.lang ? ` lang="${c.lang}"` : ''}>
	import Child from './Child.svelte';
	let { a, b, c, v, r, rest } = {};${c.script ? `\n\t${c.script}` : ''}
	function f() {
		return act;
	}
	function act() {}
	function trans() {
		return {};
	}
</script>

${c.template}
`;
}

// ---- the model ---------------------------------------------------------------------------------
const inputs = cases.map((c) => convert(source(c), c.options));
const parsed = await runAst(
	cases.map((c, k) => astItem(source(c), { fragments: inputs[k].syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/** @param {any[]} xs */
const runCheck = (xs) => JSON.parse(execFileSync(BIN, ['check'], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));
const outs = runCheck(
	parsed.map((p, k) => {
		if (!p.ok) throw new Error(`${cases[k].name}: the model rejects the source text: ${JSON.stringify(p.error)}`);
		return { ...inputs[k], component: p.component };
	})
);
const other = runCheck(inputs);

/** The spans of the items of all start tags in a template. @param {any} x @param {string[]} out */
function itemSpans(x, out = []) {
	if (Array.isArray(x)) for (const y of x) itemSpans(y, out);
	else if (x && typeof x === 'object') {
		if (Array.isArray(x.attributes))
			for (const i of x.attributes) {
				const [v] = Object.values(i);
				const { span } = v.span ? v : (v.a ?? v.d);
				out.push(`${span.start}-${span.stop}`);
			}
		for (const y of Object.values(x)) itemSpans(y, out);
	}
	return out;
}
// the hypotheses `DistinctItems` and `NoClassNameAt` of the theorems
parsed.forEach((p, k) => {
	const spans = itemSpans(p.component.fragment);
	const items = new Set(spans);
	if (!items.size) throw new Error(`${cases[k].name}: no item of a start tag found`);
	if (items.size !== spans.length) throw new Error(`${cases[k].name}: two items have the same span (DistinctItems)`);
	for (const c of inputs[k].static.classNames)
		for (const { name, span } of c.names)
			if (name.startsWith('$') && items.has(`${span.start}-${span.stop}`)) throw new Error(`${cases[k].name}: a class name has the span of an item (NoClassNameAt)`);
});

/** @param {any} r @param {string} severity @returns {string[]} */
const codes = (r, severity) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === severity).map((/** @type {any} */ d) => d.code);

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || other[k].error) throw new Error(`${c.name}: ${r.error ?? other[k].error}`);
	const errors = [...new Set(codes(r, 'error'))];
	if (errors.join() !== [...new Set(codes(other[k], 'error'))].join() || r.mode !== other[k].mode)
		throw new Error(`${c.name}: the abstract syntax of convert.js gives ${JSON.stringify(other[k])}, that of the model ${JSON.stringify(r)}`);
	// the specification does not order early errors
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const outcome = errors[0] ?? 'compile';
	if (c.probe) {
		if (outcome !== c.probe) throw new Error(`${c.name}: ${outcome}, expected ${c.probe}`);
		return;
	}
	stats[outcome] = (stats[outcome] ?? 0) + 1;
	const options = Object.keys(c.options).length ? `\tcompileOptions: ${JSON.stringify(c.options)},\n` : '';
	const result = errors.length ? `\tkind: 'compile-error',\n${options}\terror: { code: '${errors[0]}' }\n` : `\tkind: 'compile'${options ? ',\n' + options.replace(/,\n$/, '') : ''}\n`;
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/15-components-02.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic, Annex D, \`check\`; mode ${r.mode}). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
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
	console.log(`90-formal-pkg-15-components-02: ${files.size / 3} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: files.size / 3, ...stats }, null, 1));
}
