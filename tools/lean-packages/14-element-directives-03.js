#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-03) for the classes of
 * elements with `class:` directives (spec/14-element-directives/03-class-directive.md) from the Lean
 * models.
 *
 * Runtime tests: a template is mounted in the values of the first step and updated to those of the
 * others. The expected elements, namespaces and class lists after each step are what `svelte-model
 * class-directives` computes (formal/lean/SvelteRender/Pkg14ElementDirectives03*.lean: `run`, the
 * function that the theorems are about), and so is, after mounting, whether an element has a
 * `class` attribute. The order of the classes and an empty attribute that remains after an update
 * are implementation-defined (Annex E) and not compared. The abstract syntax of the inputs is what
 * the model constructs from its own parse of the source text (`svelte-model ast`).
 *
 * Static tests: the errors and warnings are those of `svelte-model check`.
 *
 * Not here, because the reference disagrees with the specification: a class value 0 or false on an
 * element with a spread attribute or on `<svelte:element>`, and the name `__proto__`. Nor a quoted
 * `class` value whose array is mutated in place: the specification does not say whether the value
 * of the attribute has then changed.
 *
 *   node tools/lean-packages/14-element-directives-03.js [--check]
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
const NAME = '90-formal-pkg-14-element-directives-03';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `steps`: the values of the variables of the script in each step, as texts that are expressions of
 * JavaScript and of the tiny language of the model; a variable that a step does not name keeps its
 * value. `stores`: the same for stores. `styled`: the element names of the selectors of the style
 * element. `client`: only client rendering, without hydration. `created`: every step creates all
 * elements again, so that whether they have a `class` attribute is compared after each step.
 * @typedef {{ created?: boolean, name: string, spec: string[], description: string, template: string, steps: Array<Record<string, string>>, stores?: Array<Record<string, string>>, styled?: string[], legacy?: boolean, client?: boolean }} Run
 */
/** @type {Run[]} */
const runs = [];

runs.push({
	name: 'truthy',
	spec: ['class.truthy', 'class.update', 'class.set'],
	description: 'Truthy and falsy values of every type, one after the other',
	template: `<p class:on={v}></p>
<p class="k" class:on={v}></p>
<p class="on k" class:on="{v}"></p>
<p class:off={!v} class:on={v}></p>
<p {...{ id: 'x' }} class:on={v}></p>`,
	steps: ['1', '0', "'a'", "''", '[]', 'null', '{}', 'undefined', 'true', 'false', "'false'"].map((v) => ({ v }))
});
runs.push({
	name: 'no-attribute',
	spec: ['class.no-attribute', 'class.truthy', 'class.spread', 'class.svelte-element', 'class.svg'],
	description: 'An empty set of classes after mounting, for each kind of base and host',
	template: `<p class:a={v}></p>
<p class="a" class:a={v}></p>
<p class="" class:a={v}></p>
<p class={'a'} class:a={v}></p>
<p class={null} class:a={v}></p>
<p class={undefined} class:a={v}></p>
<p class={e} class:a={v}></p>
<p class={[]} class:a={v}></p>
<p class={{ a: true, b: false }} class:a={v}></p>
<p class="{e}" class:a={v}></p>
<p {...{}} class:a={v}></p>
<p {...{ class: 'a' }} class:a={v}></p>
<p {...{ class: null }} class:a={v}></p>
<p class="b" {...{ class: undefined }} class:a={v}></p>
<svelte:element this={'p'} class:a={v}></svelte:element>
<svelte:element this={'p'} class="a" class:a={v}></svelte:element>
<svg class:a={v}><g class="a" class:a={v}></g></svg>`,
	steps: [{ v: 'false', e: "''" }, { v: 'true' }]
});
runs.push({
	name: 'precedence-order',
	spec: ['class.precedence', 'class.update'],
	description: 'Directives before, between and after the class attribute that has their names',
	template: `<p class="a b" class:a={x} class:b={y}></p>
<p class:a={x} class="a b" class:b={y}></p>
<p class:a={x} class:b={y} class="a b"></p>
<p class:b={y} class={'a b k'} class:a={x}></p>
<p class:a={x} {...{ class: 'a b k' }} class:b={y}></p>
<svelte:element this={'p'} class:a={x} class="a b" class:b={y}></svelte:element>`,
	steps: [{ x: 'false', y: 'true' }, { x: 'true' }, { y: 'false' }, { x: 'false', y: 'true' }]
});
runs.push({
	name: 'precedence-values',
	spec: ['class.precedence', 'class.set', 'class.update'],
	description: 'Class names that come from the string, array and object values of the class attribute',
	template: `<p class={c} class:a={v}></p>
<p class="{c}" class:q={v}></p>
<p class={['k', c]} class:a={v} class:k={!v}></p>
<p class={{ a: v, b: !v, 'c d': true }} class:a={!v} class:c={v}></p>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>`,
	steps: [
		{ v: 'false', c: "'a b'" },
		{ c: "['a', ['b', { a: true, c: 1 }], null]" },
		{ v: 'true' },
		{ c: '{ a: false, b: true }' },
		{ v: 'false' },
		{ c: '{ a: true, b: false, z: 1 }' },
		{ c: 'null' }
	]
});
runs.push({
	name: 'precedence-names',
	spec: ['class.precedence', 'class.name.verbatim'],
	description: 'Other classes that contain the name of a directive, or differ from it in case',
	template: `<p class="a aa a-a A b-a a_b" class:a={v}></p>
<p class="aa a a" class:a={v} class:A={!v}></p>
<p class="ab" class:a={v} class:b={!v}></p>`,
	steps: [{ v: 'false' }, { v: 'true' }, { v: 'false' }]
});
runs.push({
	name: 'set-tokens',
	spec: ['class.set', 'class.truthy'],
	description: 'Bases with several kinds of white space, duplicates, and texts with expressions',
	template: `<p class="  a	b
  c a " class:a={v}></p>
<p class="x{t} y-{t}z {t}" class:y-tz={v}></p>
<p class={w} class:b={v} class:d={!v}></p>
<p class={5} class:a={v}></p>
<p class={false} class:a={v}></p>`,
	steps: [{ v: 'false', t: "'t'", w: "'a  b\\tc\\nb'" }, { v: 'true' }, { t: "'u v'" }, { w: "'b'" }, { v: 'false' }]
});
runs.push({
	name: 'scoped',
	spec: ['class.set', 'class.no-attribute', 'class.spread', 'class.svelte-element'],
	description: 'The scoping class is there whatever the directives and the base are',
	template: `<p class:a={v}></p>
<p class="a" class:a={v}></p>
<p class={c} class:a={v}></p>
<p {...{ class: c }} class:a={v}></p>
<b class="a" class:a={v}></b>
<svelte:element this={'p'} class={c} class:a={v}></svelte:element>`,
	steps: [{ v: 'false', c: 'null' }, { v: 'true' }, { c: "'k'" }, { v: 'false' }, { c: 'null' }],
	styled: ['p']
});
for (const legacy of [false, true])
	runs.push({
		name: `update-${legacy ? 'legacy' : 'runes'}`,
		spec: ['class.update', 'class.set'],
		description: `Changes of one condition, of the class attribute, of both and of neither ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p class={c} class:a={x} class:b={y} id={z}></p>
<p class="{c} k" class:a={x} class:b={y}></p>
<div class:a={x}><p class={c} class:b={y}>{z}</p></div>`,
		steps: [
			{ c: "'c'", x: 'true', y: 'false', z: "'0'" },
			{ x: 'false' },
			{ y: 'true' },
			{ c: "'a d'" },
			{ z: "'1'" },
			{ x: 'true', y: 'false', c: "'b'" },
			{ x: '2' },
			{ c: "'b a'", x: 'false' },
			{ c: "''" }
		],
		legacy
	});
for (const legacy of [false, true])
	runs.push({
		name: `spread-${legacy ? 'legacy' : 'runes'}`,
		spec: ['class.spread', 'class.precedence', 'class.update'],
		description: `The class of the merged object, that of the last class in source order, when it changes and goes away ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p {...o} class:a={v}></p>
<p class="a k" {...o} class:a={v}></p>
<p {...o} class="a k" class:b={v}></p>
<p class:b={v} {...o} {...q} class:a={!v}></p>
<svg {...o} class:a={v}></svg>
<svelte:element this={'p'} {...o} class:a={v}></svelte:element>`,
		steps: [
			{ v: 'false', o: "{ class: 'a b' }", q: '{}' },
			{ v: 'true' },
			{ o: "{ title: 't' }" },
			{ v: 'false' },
			{ o: "{ class: ['b', { a: true, d: 1 }], title: 't' }" },
			{ q: "{ class: 'q b' }" },
			{ o: '{ class: null }', v: 'true' },
			{ o: '{}', q: '{}' }
		],
		legacy
	});
runs.push({
	name: 'svg-mathml',
	spec: ['class.svg', 'class.set', 'class.update'],
	description: 'SVG and MathML elements, and HTML elements in foreignObject',
	template: `<svg class="s a" class:a={v}><g class:a={v} class:b={!v}></g><foreignObject class={c} class:a={v}><p class={c} class:a={v}></p></foreignObject></svg>
<math class:a={v}><mi class={c} class:a={v}></mi></math>
<svelte:element this={'svg'} class={c} class:a={v}></svelte:element>`,
	steps: [{ v: 'false', c: "'a b'" }, { v: 'true' }, { c: '{ c: true }' }, { v: 'false' }]
});
runs.push({
	name: 'svelte-element',
	spec: ['class.svelte-element', 'class.update'],
	description: 'The element of svelte:element when its tag changes, goes away and comes back',
	template: `<svelte:element this={t} class={c} class:a={v} class:b={!v}><p class:a={v}></p></svelte:element>
<svelte:element this={t} {...{ class: c }} class:a={v}></svelte:element>`,
	steps: [
		{ t: "'p'", v: 'true', c: "'b k'" },
		{ v: 'false' },
		{ t: "'div'" },
		{ t: 'null', v: 'true' },
		{ t: "'section'", c: "['a', 'm']" },
		{ v: 'false' },
		{ t: "'svg'", v: 'true' }
	]
});
runs.push({
	name: 'created-later',
	spec: ['class.no-attribute', 'class.svelte-element', 'class.set'],
	description: 'Elements that an update creates have a class attribute only if they have a class',
	template: `<svelte:element this={t} class={c} class:a={v}><p class="a" class:a={v}></p><p class={c} class:a={v}></p><p {...{ class: c }} class:a={v}></p></svelte:element>
<svelte:element this={t} {...{ class: c }} class:a={v}></svelte:element>
<svelte:element this={t} class:a={v}></svelte:element>`,
	steps: [
		{ t: "'div'", v: 'true', c: "'a'" },
		{ t: "'article'", v: 'false' },
		{ t: "'section'", c: 'null' },
		{ t: "'b'", v: 'true' },
		{ t: "'svg'", v: 'false' },
		{ t: "'i'", c: "['a', 'k']" }
	],
	created: true
});
for (const legacy of [false, true])
	runs.push({
		name: `other-items-${legacy ? 'legacy' : 'runes'}`,
		spec: ['class.truthy', 'class.precedence', 'class.update'],
		description: `Elements that also have bindings, handlers, style: directives and other attributes ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<input class="a k" bind:value={s} class:a={v}>
<p bind:this={el} ${legacy ? 'on:click|once={() => {}}' : 'onclick={null}'} class={s} class:a={v} style:color={s} title={s}></p>
<details bind:open={w} {...{ class: s }} bind:this={em} class:a={!v}></details>
<svelte:element this={'p'} bind:this={en} class={s} class:a={v} style:color="red"></svelte:element>`,
		steps: [{ v: 'false', s: "'a b'", el: 'null', em: 'null', en: 'null', w: 'false' }, { v: 'true' }, { s: "'c'" }, { v: 'false', s: "'a'" }],
		legacy
	});
runs.push({
	name: 'verbatim',
	spec: ['class.name.verbatim'],
	description: 'Names with colons, hyphens, brackets, upper case letters, character references and other code points',
	template: `<p class:sm:flex={v} class:hover:sm:Aa={v} class:Aa={v} class:aa={!v} class:a-b={v} class:--x={v}></p>
<p class:a&amp;b={v} class:&lt;={v} class:&#97;={!v} class:a&={v}></p>
<p class:w-[10%]={v} class:!m={v} class:1={v} class:été={v} class:constructor={v} class:.a={v} class:a.b={!v}></p>
<p {...{}} class:sm:flex={v} class:a&amp;b={v} class:Aa={v}></p>
<svelte:element this={'p'} class:sm:flex={v} class:a&amp;b={v}></svelte:element>`,
	steps: [{ v: 'true' }, { v: 'false' }, { v: 'true' }]
});
for (const legacy of [false, true])
	runs.push({
		name: `shorthand-${legacy ? 'legacy' : 'runes'}`,
		spec: ['class.shorthand', 'class.truthy'],
		description: `Shorthand directives for variables and store subscriptions, and the same with their values ${legacy ? 'in legacy mode' : 'in runes mode'}`,
		template: `<p class:active></p>
<p class:active={active}></p>
<p class="active k" class:active class:$live></p>
<p class="active k" class:active={active} class:$live={$live}></p>
<svelte:element this={'p'} class:$live class:active></svelte:element>`,
		steps: [{ active: 'true' }, { active: "''" }, {}, { active: '1' }, {}],
		stores: [{ live: 'false' }, { live: "'x'" }, { live: 'null' }, {}, { live: '[]' }],
		legacy
	});
runs.push({
	name: 'shorthand-spread',
	spec: ['class.shorthand', 'class.spread'],
	description: 'Shorthand directives for a variable and a store subscription on an element with a spread attribute',
	template: `<p {...{ class: '$live k' }} class:$live class:active></p>`,
	steps: [{ active: 'true' }, { active: "''" }, {}],
	stores: [{ live: 'false' }, { live: '1' }, { live: 'null' }],
	// the server output of the reference is wrong (class-shorthand-store-spread-server, Annex F)
	client: true
});
runs.push({
	name: 'modifiers',
	spec: ['class.modifiers', 'class.shorthand'],
	description: 'Modifiers of class: directives are ignored',
	template: `<p class:v|m class:b|m|n={!v} class="b"></p>
<p class:a|important|a={v} class:b|global={!v}></p>
<p {...{}} class:v|once></p>
<svelte:element this={'p'} class:v|m|m></svelte:element>`,
	steps: [{ v: 'true' }, { v: 'false' }, { v: 'true' }]
});

/** @type {Array<{ name: string, spec: string[], description: string, script: string, template: string }>} */
const statics = [
	{
		name: 'static-reference',
		spec: ['class.shorthand', 'class.modifiers'],
		description: 'Shorthand directives, with and without modifiers, refer to the variables that they name, as their written values do',
		script: '\tlet a = true;\n\tlet b = true;\n\tlet c = true;\n\tlet d = true;\n\tfunction f() {\n\t\ta = b = c = d = false;\n\t}\n\tf();',
		template: '<p class:a class:b={b} class:c|m></p>'
	},
	{
		name: 'static-duplicate',
		spec: ['class.shorthand', 'class.modifiers'],
		description: 'A shorthand directive with a modifier and a directive with the same name are duplicates',
		script: '\tlet a = true;',
		template: '<p class:a|m class:a={a}></p>'
	}
];

// ---- the sources ---------------------------------------------------------------------------------
/** The values of all variables in each step. @param {Array<Record<string, string>>} steps */
const full = (steps) => {
	/** @type {Record<string, string>} */
	let now = {};
	return steps.map((s) => (now = { ...now, ...s }));
};

/** @param {Run} r */
function sourceOf(r) {
	const [first] = r.steps;
	const stores = r.stores?.[0] ?? {};
	const lines = [];
	if (r.stores) lines.push("import { writable } from 'svelte/store';");
	for (const [n, v] of Object.entries(first)) lines.push(r.legacy ? `let ${n} = ${v};` : `let ${n} = $state(${v});`);
	for (const [n, v] of Object.entries(stores)) lines.push(`const ${n} = writable(${v});`);
	lines.push('const steps = [', '\t() => {},');
	r.steps.slice(1).forEach((s, k) => {
		const sets = [
			...Object.entries(s).map(([n, v]) => `${n} = ${v};`),
			...Object.entries(r.stores?.[k + 1] ?? {}).map(([n, v]) => `${n}.set(${v});`)
		];
		lines.push(`\t() => { ${sets.join(' ')} }${k + 2 === r.steps.length ? '' : ','}`);
	});
	lines.push('];', 'export function step(k) {', '\tsteps[k]();', '}');
	const style = r.styled ? `\n<style>\n${r.styled.map((s) => `\t${s} { color: red; }`).join('\n')}\n</style>\n` : '';
	return `<script>\n${lines.map((l) => (l ? `\t${l}` : l)).join('\n')}\n</script>\n\n${r.template}\n${style}`;
}

/** @param {{ spec: string[], description: string }} c @param {string} from @param {string} body */
const testFile = (c, from, body) =>
	`// Generated by tools/lean-packages/14-element-directives-03.js from the Lean model\n` +
	`// (${from}). Do not edit: regenerate.\n` +
	`import { defineTest } from '#harness';\n\n` +
	`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
	`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n${body}\n});\n`;

/** @param {string} command @param {any[]} xs */
const model = (command, xs) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(xs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** @type {Map<string, string>} */
const files = new Map();

{
	const texts = runs.map(sourceOf);
	const parsed = await runAst(texts.map((t, k) => astItem(t, { fragments: convert(t, { runes: !runs[k].legacy }).syntax.fragments })), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
	const outs = model(
		'class-directives',
		runs.map((r, k) => {
			if (!parsed[k].ok) throw new Error(`${r.name}: the model rejects the source text: ${JSON.stringify(parsed[k].error)}`);
			const vars = full(r.steps);
			const stores = full(r.stores ?? r.steps.map(() => ({})));
			return { component: parsed[k].component, styled: r.styled ?? [], steps: vars.map((s, i) => ({ vars: Object.entries(s), stores: Object.entries(stores[i]) })) };
		})
	);
	runs.forEach((r, k) => {
		if (outs[k].error) throw new Error(`${r.name}: ${outs[k].error}`);
		/** @type {any[][]} */
		const steps = outs[k].steps;
		for (const h of steps[0])
			if (h.attribute !== (h.classes.length > 0 || h.scoped)) throw new Error(`${r.name}: whether ${h.tag} has a class attribute is implementation-defined`);
		if (r.created) {
			const tags = full(r.steps).map((s) => s.t);
			if (tags.some((t, i) => i > 0 && t === tags[i - 1])) throw new Error(`${r.name}: a step keeps the elements`);
			if (steps.flat().some((h) => h.attribute !== (h.classes.length > 0))) throw new Error(`${r.name}: a base with white space`);
		}
		const attributes = `assert.deepEqual([...target.querySelectorAll('*')].map((el) => el.hasAttribute('class')), `;
		const row = (/** @type {any} */ h) => `${h.ns === 'html' ? '' : `${h.ns}:`}${h.tag}${h.classes.map((/** @type {string} */ c) => ` ${c}`).join('')}${h.scoped ? ' (scoped)' : ''}`;
		const expected = steps.map((hs) => `\t\t\t[${hs.map((h) => JSON.stringify(row(h))).join(', ')}]`).join(',\n');
		files.set(`${r.name}/main.svelte`, texts[k]);
		files.set(
			`${r.name}/test.js`,
			testFile(
				r,
				'formal/lean/SvelteRender, Annex D, `class-directives`',
				`\tkind: 'runtime',${r.client ? `\n\tmodes: ['client'],` : ''}
	compileOptions: ${JSON.stringify({ runes: !r.legacy })},
	test({ target, assert, instance, flushSync }) {
		const ns = { 'http://www.w3.org/2000/svg': 'svg:', 'http://www.w3.org/1998/Math/MathML': 'mathml:' };
		// the elements, each with its sorted classes and whether it has a scoping class
		const elements = () => [...target.querySelectorAll('*')].map((el) => {
			const classes = [...new Set((el.getAttribute('class') ?? '').split(/[ \\t\\n\\f\\r]+/).filter(Boolean))].sort();
			const own = classes.filter((c) => !c.startsWith('svelte-'));
			return (ns[el.namespaceURI] ?? '') + [el.localName, ...own].join(' ') + (own.length < classes.length ? ' (scoped)' : '');
		});
		const steps = [
${expected}
		];
${r.created ? `		const attributes = ${JSON.stringify(steps.map((hs) => hs.map((h) => h.attribute)))};` : `		${attributes}${JSON.stringify(steps[0].map((h) => h.attribute))});`}
		steps.forEach((expected, k) => {
			if (k) {
				instance.step(k);
				flushSync();
			}
			assert.deepEqual(elements(), expected, \`step \${k}\`);${r.created ? `\n			${attributes}attributes[k], \`attributes of step \${k}\`);` : ''}
		});
	}`
			)
		);
	});
}
{
	const texts = statics.map((c) => `<script>\n${c.script}\n</script>\n\n${c.template}\n`);
	const outs = model('check', texts.map((t) => {
		// the oracle parses with the reference, which rejects a duplicate while it parses
		const read = t.replace(/class:a\|m class:a=/, 'class:a|m class:z=');
		const input = convert(read, { runes: true });
		if (read === t) return input;
		return JSON.parse(JSON.stringify(input).replace('"name":"z"', '"name":"a"'));
	}));
	statics.forEach((c, k) => {
		if (outs[k].error) throw new Error(`${c.name}: ${outs[k].error}`);
		const of = (/** @type {string} */ s) => outs[k].diagnostics.filter((/** @type {any} */ d) => d.severity === s).map((/** @type {any} */ d) => d.code).sort();
		const [errors, warnings] = [of('error'), of('warning')];
		if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
		const result = errors.length ? `\tkind: 'compile-error',\n\tcompileOptions: {"runes":true},\n\terror: { code: '${errors[0]}' }` : `\tkind: 'compile-warning',\n\tcompileOptions: {"runes":true},\n\twarnings: ${JSON.stringify(warnings)}`;
		if (!errors.length && !warnings.length) throw new Error(`${c.name}: no diagnostics`);
		files.set(`${c.name}/main.svelte`, texts[k]);
		files.set(`${c.name}/test.js`, testFile(c, 'formal/lean/SvelteStatic, Annex D, `check`', result));
	});
}

// ---- the files ---------------------------------------------------------------------------------
const names = [...runs, ...statics].map((c) => c.name);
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
	console.log(`${NAME}: ${names.length} tests`);
}
