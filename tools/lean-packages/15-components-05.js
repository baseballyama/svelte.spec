#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-05) for the props that the
 * snippet blocks and the content of a component element give, for the place of an instance in the DOM,
 * and for recursive components (chapter 15) from the Lean models.
 *
 * The expected DOM on mount and after each step is the one that `svelte-model component-content`
 * computes (formal/lean/SvelteRender/Pkg15Components05*.lean) for the templates below; in names-* it
 * gives the names of the props. Families:
 *
 * - absent-*, present-*: which content is a `children` prop (component.props.children-absent,
 *   component.props.children);
 * - preserve-*: the same with preserveWhitespace and in `pre` elements (component.props.children-preserve-whitespace);
 * - attribute-*: an attribute `children` (component.props.children-attribute);
 * - snippets-*, names-*: direct and nested snippet blocks (component.props.snippets), also next to
 *   spread attributes;
 * - content-*: content that a child renders any number of times, and updates of the parent
 *   (component.props.children);
 * - place-*: the DOM around an instance (component.instance.in-place);
 * - recursive-*: components that import themselves or each other (component.recursive).
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text
 * (`svelte-model ast`). No white space is added to the templates, and the text of the DOM is compared
 * exactly on the client.
 *
 *   node tools/lean-packages/15-components-05.js [--check]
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
const NAME = '90-formal-pkg-15-components-05';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * A component: the props that it declares, with default values, the components that it imports, and
 * its template.
 * @typedef {{ props?: Record<string, string | null>, uses?: string[], template: string }} Component
 */
/**
 * `state`: the values of the variables of the main component before the first step; `steps`: the
 * variables that each step assigns; `head`: what stands before the root element of the main template.
 * @typedef {{ name: string, spec: string[], description: string, options?: Record<string, unknown>,
 *   state?: Record<string, string>, steps?: Array<Record<string, string>>, head?: string, main: string,
 *   components: Record<string, Component> }} Case
 */

/** Prints whether it has a prop `children`, and renders it. @type {Component} */
const HAS = { props: { n: null, children: null }, template: `<i>{n}: {children === undefined ? 'none' : 'passed'}</i>` };
/** Prints a prop `children` that is not a snippet, or its default value. @type {Component} */
const VALUE = { props: { n: null, children: "'default'" }, template: '<i>{n}: {children}</i>' };
/** Renders its snippet props between marks. @type {Component} */
const SLOTS = {
	props: { children: null, row: null, head: null },
	template: `<div>head[{@render head?.()}] row[{@render row?.(1, 'x')}{@render row?.(2, 'y')}] children[{@render children?.()}]</div>`
};

const PROPS = {
	absent: 'component.props.children-absent',
	content: 'component.props.children',
	preserve: 'component.props.children-preserve-whitespace',
	attribute: 'component.props.children-attribute',
	snippets: 'component.props.snippets',
	place: 'component.instance.in-place',
	recursive: 'component.recursive'
};

/** @type {Case[]} */
const cases = [
	{
		name: 'absent-kinds',
		spec: [PROPS.absent],
		description: 'A component element whose content has only children white space (also from character references), comments and other snippet blocks has no children prop',
		main:
			`<Has n="self-closing" /><Has n="empty"></Has><Has n="white space"> \t\n </Has><Has n="references">&#32;&#9;&#10;&#13;</Has>` +
			`<Has n="comment"> <!-- c --> <!-- d --></Has><Has n="snippet block"> {#snippet row()}r{/snippet} <!-- c --></Has>` +
			`<Value n="default"> {#snippet row()}r{/snippet}</Value>`,
		components: { Has: HAS, Value: VALUE }
	},
	{
		name: 'present-kinds',
		spec: [PROPS.content, PROPS.absent],
		description: 'One node other than children white space, a comment and a snippet block makes the content the children prop: also U+00A0, another space separator, a form feed, an empty expression, a const tag or a block that renders nothing',
		main:
			`<Has n="text">a</Has><Has n="U+00A0">&nbsp;</Has><Has n="U+2003">\u2003</Has><Has n="U+000C">\f</Has><Has n="expression">{''}</Has>` +
			`<Has n="const tag">{@const q = 1}</Has><Has n="if block">{#if false}a{/if}</Has><Has n="element"><b></b></Has>` +
			`<Has n="component"><Has n="inner" /></Has><Has n="among others"> <!-- c -->{#snippet row()}r{/snippet}&nbsp;</Has>`,
		components: { Has: HAS }
	},
	{
		name: 'preserve-option',
		spec: [PROPS.preserve, PROPS.absent],
		description: 'With the preserveWhitespace option, a text node of white space is passed as the children prop; without a text node there is none',
		options: { preserveWhitespace: true },
		main: `<Has n="white space"> </Has><Has n="references">&#32;</Has><Has n="after a comment"><!-- c --> </Has><Has n="beside a snippet block">{#snippet row()}r{/snippet} </Has><Has n="empty"></Has><Has n="comment"><!-- c --></Has><Has n="snippet block">{#snippet row()}r{/snippet}</Has>`,
		components: { Has: HAS }
	},
	{
		name: 'preserve-replaces-snippet',
		spec: [PROPS.preserve, PROPS.snippets],
		description: 'With the preserveWhitespace option, white space beside a snippet block named children is passed in place of the snippet block; without white space, and for other snippet blocks, the snippet block is passed',
		options: { preserveWhitespace: true },
		main: `<Slots>  {#snippet children()}block{/snippet}</Slots><Slots>{#snippet children()}block{/snippet}</Slots><Slots> {#snippet head()}head{/snippet}</Slots>`,
		components: { Slots: SLOTS }
	},
	{
		name: 'preserve-options-element',
		spec: [PROPS.preserve],
		description: 'The preserveWhitespace attribute of svelte:options has the same effect as the compile option, at every depth of the template',
		head: '<svelte:options preserveWhitespace={true} />',
		main: `<Has n="white space"> </Has><p>{#if true}<Has n="nested">\n</Has>{/if}</p><Has n="empty"></Has><Slots> {#snippet children()}block{/snippet}</Slots>`,
		components: { Has: HAS, Slots: SLOTS }
	},
	{
		name: 'preserve-pre',
		spec: [PROPS.preserve, PROPS.absent],
		description: 'Inside a pre element white space alone is passed as the children prop as with the option, at any depth, and replaces a snippet block named children; outside of it there is none, also when the child renders its children in a pre element',
		main:
			`<pre><Has n="in pre"> </Has><b>{#if true}<Has n="nested"> </Has>{/if}</b><Has n="empty"></Has><Has n="comment"><!-- c --></Has><Slots> {#snippet children()}block{/snippet}</Slots></pre>` +
			`<Has n="after pre"> </Has><Pre> </Pre>`,
		components: { Has: HAS, Slots: SLOTS, Pre: { props: { children: null }, template: `<pre>{children === undefined ? 'none' : 'passed'}</pre>` } }
	},
	{
		name: 'attribute-forms',
		spec: [PROPS.attribute],
		description: 'Every form of an attribute named children gives the children prop next to content: shorthand, quoted, several chunks and no value',
		state: { a: "'value'", children: "'short'" },
		steps: [{ children: "'other'" }, { a: "'again'" }],
		main:
			`<Value n="shorthand" {children}>content</Value><Value n="quoted" children="{a}">content</Value>` +
			`<Value n="chunks" children="x{a}y">content</Value><Value n="no value" children>content</Value>`,
		components: { Value: VALUE }
	},
	{
		name: 'attribute-value',
		spec: [PROPS.attribute],
		description: 'An attribute named children gives the children prop, whatever the content is; when its value becomes undefined the child sees its default value and not the content',
		state: { a: "'value'" },
		steps: [{ a: 'undefined' }, { a: 'null' }, { a: "'again'" }],
		main:
			`<Value n="content" children={a}>content</Value><Value n="empty" children={a} /><Value n="element" children={a}><b>{a}</b>{#snippet row()}r{/snippet}</Value>` +
			`<Value n="text" children="t">content</Value><Has n="undefined" children={undefined}>content</Has><Has n="value" children={a}>content</Has>`,
		components: { Value: VALUE, Has: HAS }
	},
	{
		name: 'attribute-preserve',
		spec: [PROPS.attribute],
		description: 'With the preserveWhitespace option too, an attribute named children is not replaced by the content',
		options: { preserveWhitespace: true },
		main: `<Value n="white space" children="t"> </Value><Value n="content" children="t"> a </Value>`,
		components: { Value: VALUE }
	},
	{
		name: 'snippets-direct',
		spec: [PROPS.snippets],
		description: 'Each direct snippet block of a component element is the prop of its name, with its parameters and its body; the other content is the children prop, or a snippet block named children is',
		state: { a: '1' },
		steps: [{ a: '2' }],
		main:
			`<Slots>one{#snippet row(i, s)}<b>{i}{s}{a}</b>{/snippet} two {a}{#snippet head()}h{a}{/snippet}</Slots>` +
			`<Slots>{#snippet children()}block {a}{/snippet}{#snippet row(i)}({i}){/snippet}</Slots>` +
			`<Slots>{#snippet head()}{@render row(0, 'h')}{/snippet}{#snippet row(i, s)}[{i}{s}]{/snippet}{@render row(9, 'c')}</Slots>`,
		components: { Slots: SLOTS }
	},
	{
		name: 'snippets-nested',
		spec: [PROPS.snippets],
		description: 'A snippet block in an element, a block or a component of the content is part of the content and not a prop of the outer component',
		main:
			`<Slots><p>{#snippet row(i, s)}nested {i}{s}{/snippet}{@render row(5, 'n')}</p></Slots>` +
			`<Slots>{#if true}{#snippet head()}in if{/snippet}{@render head()}{/if}</Slots>` +
			`<Slots><Slots>{#snippet head()}inner{/snippet}</Slots></Slots>` +
			`<Slots><p>{#snippet children()}in p{/snippet}</p></Slots>`,
		components: { Slots: SLOTS }
	},
	{
		name: 'content-any-number',
		spec: [PROPS.content],
		description: 'A child renders its children zero or more times, at several places and in blocks; each rendering has the values of the parent and is updated',
		state: { a: '1', n: '[1, 2]' },
		steps: [{ a: '2' }, { n: '[]' }, { a: '3' }, { n: '[4, 5, 6]' }, { a: '4' }],
		main: `<Many {n}>{a}<b>{a + 1}</b></Many>`,
		components: {
			Many: { props: { n: null, children: null }, template: '{@render children()}|{@render children()}|{#each n as i}<p>{i}:{@render children()}</p>{/each}{#if n.length}<div>{@render children()}</div>{/if}' }
		}
	},
	{
		name: 'content-scope',
		spec: [PROPS.content],
		description: 'The content is evaluated in the scope of the component element: the names of the child are not visible in it, and those of the blocks around the element are',
		state: { a: "'parent'", xs: "['x', 'y']" },
		steps: [{ a: "'changed'" }, { xs: "['y', 'z', 'w']" }],
		main: `<Shadow>{a}</Shadow>{#each xs as x, i}<Shadow x="attribute">{a}{x}{i}<Shadow>{x}{a}</Shadow></Shadow>{/each}`,
		components: {
			Shadow: { props: { children: null, x: "'x of the child'", a: "'a of the child'" }, template: '{#each [7] as i}<div>{x}, {a}, {i}: {@render children()}</div>{/each}' }
		}
	},
	{
		name: 'place-siblings',
		spec: [PROPS.place],
		description: 'The nodes of an instance are at the place of the component element, with no element around them, for templates with no node, one node, text and several nodes, at the root, in elements and between instances',
		main:
			`a<Text /><Two />b<ul><li>1</li><Items /><li>4</li></ul><table><tbody><Row /><tr><td>r</td></tr><Row /></tbody></table>` +
			`<p><Nothing /></p><p>c<Nothing />d</p><Text /><Text />{#if true}<Two />e{/if}<Nothing />`,
		components: {
			Text: { template: '(text)' },
			Two: { uses: ['Text'], template: '<b>1</b><Text /><b>2</b>' },
			Items: { template: '<li>2</li><li>3</li>' },
			Row: { template: '<tr><td>c</td></tr>' },
			Nothing: { template: '<!-- nothing -->' }
		}
	},
	{
		name: 'place-updates',
		spec: [PROPS.place],
		description: 'An instance stays at the place of its element when the number of its nodes and of the nodes around it changes, and when it is created later',
		state: { xs: '[1, 2]', on: 'true', kids: '[]' },
		steps: [{ kids: "['k']" }, { xs: '[]' }, { kids: "['l', 'm']", xs: '[3]' }, { on: 'false' }, { kids: "['n']" }, { on: 'true' }],
		main: `<div>{#each xs as x}<i>{x}</i>{/each}<List {kids} />{#if on}<b>on</b><List {kids}>!</List>{:else}<List kids={['else']} />{/if}<List {kids} />end</div>`,
		components: {
			List: { props: { kids: null, children: null }, template: '{#each kids as k}<u>{k}</u>{/each}{@render children?.()}' }
		}
	},
	{
		name: 'recursive-tree',
		spec: [PROPS.recursive],
		description: 'A component that imports itself renders a tree of any depth, and follows changes of the tree',
		state: { t: "{ label: 'a', kids: [{ label: 'b', kids: [{ label: 'c', kids: [] }] }, { label: 'd', kids: [] }] }" },
		steps: [
			{ t: "{ label: 'a', kids: [] }" },
			{ t: "{ label: 'e', kids: [{ label: 'f', kids: [{ label: 'g', kids: [{ label: 'h', kids: [{ label: 'i', kids: [] }] }] }] }] }" }
		],
		main: '<Tree node={t} />',
		components: {
			Tree: { props: { node: null }, uses: ['Tree'], template: '<ul><li>{node.label}</li>{#each node.kids as k}<Tree node={k} />{/each}</ul>' }
		}
	},
	{
		name: 'recursive-guarded',
		spec: [PROPS.recursive, PROPS.content],
		description: 'Components that import each other, and a component that passes its children to its own instance, recur until their condition ends the recursion',
		state: { n: '3' },
		steps: [{ n: '6' }, { n: '0' }, { n: '1' }],
		main: '<Even {n} /><Nest {n}>core {n}</Nest>',
		components: {
			Even: { props: { n: null }, uses: ['Odd'], template: '<b>even {n}{#if n > 0}<Odd n={n - 1} />{/if}</b>' },
			Odd: { props: { n: null }, uses: ['Even'], template: '<i>odd {n}{#if n > 0}<Even n={n - 1} />{/if}</i>' },
			Nest: { props: { n: null, children: null }, uses: ['Nest'], template: '{#if n > 0}<div><Nest n={n - 1}>{n}{@render children()}</Nest></div>{:else}{@render children()}{/if}' }
		}
	}
];

/**
 * The names of the props that the content gives next to a spread attribute: whether the child gets its
 * `children` and `row` from the content or from the object that is spread.
 */
const NAMES = {
	name: 'names-spread',
	spec: [PROPS.snippets, PROPS.content, PROPS.absent, PROPS.attribute],
	description: 'Next to a spread attribute with the properties children and row (and a binding of children), the content and the snippet blocks give the props of their names, and the spread attribute gives those that the content does not give, also when an attribute named children keeps the content from being passed',
	elements: [
		'<Pick {...o} />',
		'<Pick {...o}> <!-- c --></Pick>',
		'<Pick {...o}>content</Pick>',
		'<Pick {...o}>{#snippet children()}content{/snippet}</Pick>',
		'<Pick {...o}>{#snippet row()}content{/snippet} </Pick>',
		'<Pick {...o}>content{#snippet row()}content{/snippet}</Pick>',
		'<Pick {...o}><p>{#snippet row()}content{/snippet}</p></Pick>',
		'<Pick {...o} bind:children={bound}>content</Pick>',
		'<Pick children="attribute" {...o}>content</Pick>'
	],
	child: `<script>\n\tlet { children = $bindable(), row } = $props();\n</script>\n\n<i>{typeof children === 'string' ? children : 'content'}, {typeof row === 'string' ? row : 'content'}</i>\n`
};

// ---- the source texts and their abstract syntax --------------------------------------------------

/** @param {string} name @param {Component} c */
function childSource(name, c) {
	const lines = (c.uses ?? []).map((u) => `import ${u} from './${u}.svelte';`);
	const props = Object.entries(c.props ?? {});
	if (props.length) lines.push(`let { ${props.map(([k, v]) => (v === null ? k : `${k} = ${v}`)).join(', ')} } = $props();`);
	return (lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>` : '') + c.template;
}

/** @param {string} template @param {string[]} imports @param {string[]} lines */
const mainSource = (template, imports, lines, button = '', head = '') =>
	`${head}<script>\n${[...imports.map((u) => `import ${u} from './${u}.svelte';`), ...lines].map((l) => `\t${l}\n`).join('')}</script><output>${template}</output>${button}`;

/** The components that a template names. @param {string} template @param {Record<string, unknown>} components */
const named = (template, components) => Object.keys(components).filter((n) => new RegExp(`<${n}\\b`).test(template));

/** @param {Case} c */
function caseMain(c) {
	const steps = c.steps ?? [];
	const lines = Object.entries(c.state ?? {}).map(([k, v]) => `let ${k} = $state(${v});`);
	if (!steps.length) return mainSource(c.main, named(c.main, c.components), lines, '', c.head);
	lines.push('let step = 0;', 'const steps = [', ...steps.map((s, i) => `\t() => { ${Object.entries(s).map(([k, v]) => `${k} = ${v};`).join(' ')} }${i + 1 < steps.length ? ',' : ''}`), '];');
	return mainSource(c.main, named(c.main, c.components), lines, '<button onclick={() => steps[step++]()}>next</button>', c.head);
}

/** @type {string[]} */
const texts = [];
/** The index of the abstract syntax of a text. @param {string} text */
const syntaxOf = (text) => texts.push(text) - 1;

const inputs = cases.map((c) => ({
	main: syntaxOf(`${c.head ?? ''}<output>${c.main}</output>`),
	children: Object.entries(c.components).map(([name, k]) => ({ name, component: k, at: syntaxOf(k.template) }))
}));
const nameInputs = NAMES.elements.map(syntaxOf);
const parsed = await runAst(
	texts.map((text) => astItem(text, { fragments: convert(text, { runes: true }).syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
/**
 * The parameters of the snippet blocks without their parentheses, as the models of rendering take
 * them; the parser of the model keeps the parentheses. @param {any} x
 */
function bareParameters(x) {
	if (Array.isArray(x)) return x.forEach(bareParameters);
	if (!x || typeof x !== 'object') return;
	if (x.snippetBlock) {
		const { parameters } = x.snippetBlock.b;
		if (!/^\(.*\)$/s.test(parameters.text)) throw new Error(`unexpected parameters ${parameters.text}`);
		parameters.text = parameters.text.slice(1, -1);
	}
	Object.values(x).forEach(bareParameters);
}
/**
 * The template of a text. The models of rendering read `<svelte:options>` in the fragment; the parser of
 * the model lists it on its own. @param {number} at
 */
const fragment = (at) => {
	if (!parsed[at].ok) throw new Error(`the model rejects ${texts[at]}: ${JSON.stringify(parsed[at].error)}`);
	const { options, fragment } = parsed[at].component;
	return [...options.map((/** @type {any} */ e) => ({ element: { e } })), ...fragment];
};
for (const p of parsed) bareParameters(p.component);

// ---- the model -----------------------------------------------------------------------------------

const programs = cases.map((c, i) => {
	const state = { ...c.state };
	const scopes = [Object.entries(state), ...(c.steps ?? []).map((s) => Object.entries(Object.assign(state, s)))];
	return {
		main: 'Main',
		compileOptions: c.options ?? {},
		components: [
			{ name: 'Main', props: [], fragment: fragment(inputs[i].main) },
			...inputs[i].children.map((k) => ({
				name: k.name,
				props: Object.entries(k.component.props ?? {}).map(([name, d]) => ({ name, default: d })),
				fragment: fragment(k.at)
			}))
		],
		steps: scopes
	};
});
const startTags = nameInputs.map((at) => {
	const [{ element }] = fragment(at);
	return { start: element.e.attributes, children: element.e.children, preserve: false };
});
/** @type {any[]} */
const answers = JSON.parse(execFileSync(BIN, ['component-content'], { input: JSON.stringify([...programs, ...startTags]), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** The text of the canonical DOM of the model. @param {string} html */
const textOf = (html) => html.replace(/<[^>]*>/g, '').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');

// ---- the files ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();

/** @param {{ name: string, spec: string[], description: string, options?: Record<string, unknown> }} c @param {string[]} html @param {string} button */
function testFile(c, html, button) {
	const lines = [
		`\tspec: ${JSON.stringify(c.spec)},`,
		`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},`,
		`\tkind: 'runtime',`,
		...(c.options ? [`\tcompileOptions: ${JSON.stringify(c.options)},`] : []),
		`\thtml: ${JSON.stringify(html[0] + button)},`
	];
	const body = [`\t\tconst output = target.querySelector('output');`, `\t\tassert.equal(output.textContent, ${JSON.stringify(textOf(html[0]))});`];
	if (html.length > 1)
		body.push(
			`\t\tfor (const [html, text] of [\n${html.slice(1).map((h) => `\t\t\t${JSON.stringify([h, textOf(h)])}`).join(',\n')}\n\t\t]) {`,
			`\t\t\ttarget.querySelector('button').click();\n\t\t\tflushSync();\n\t\t\tassert.htmlEqual(output.outerHTML, html);\n\t\t\tassert.equal(output.textContent, text);\n\t\t}`
		);
	return (
		`// Generated by tools/lean-packages/15-components-05.js from the Lean model\n` +
		`// (formal/lean/SvelteRender, Annex D, \`component-content\`). Do not edit: regenerate.\n` +
		`import { defineTest } from '#harness';\n\n` +
		`export default defineTest({\n${lines.join('\n')}\n\ttest({ target, assert${html.length > 1 ? ', flushSync' : ''} }) {\n${body.join('\n')}\n\t}\n});\n`
	);
}

cases.forEach((c, i) => {
	const answer = answers[i];
	const failed = answer.error ?? answer.steps.find((/** @type {any} */ s) => s.error)?.error;
	if (failed) throw new Error(`${c.name}: ${JSON.stringify(failed)}`);
	files.set(`${c.name}/main.svelte`, caseMain(c));
	for (const [name, k] of Object.entries(c.components)) files.set(`${c.name}/${name}.svelte`, childSource(name, k));
	files.set(`${c.name}/test.js`, testFile(c, answer.steps.map((/** @type {any} */ s) => s.html), c.steps ? '<button>next</button>' : ''));
});

{
	const expected = answers.slice(cases.length).map((/** @type {any} */ a) => {
		if (a.error) throw new Error(`${NAMES.name}: ${JSON.stringify(a.error)}`);
		return `<i>${['children', 'row'].map((n) => (a.names.includes(n) ? 'content' : `spread ${n}`)).join(', ')}</i>`;
	});
	files.set(`${NAMES.name}/main.svelte`, mainSource(NAMES.elements.join(''), ['Pick'], [`const o = { children: 'spread children', row: 'spread row' };`, `let bound = $state('bound');`]));
	files.set(`${NAMES.name}/Pick.svelte`, NAMES.child.replace('</script>\n\n', '</script>').trimEnd());
	files.set(`${NAMES.name}/test.js`, testFile(NAMES, [`<output>${expected.join('')}</output>`], ''));
}

const names = [...cases.map((c) => c.name), NAMES.name];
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
	console.log(JSON.stringify({ tests: names.length }));
}
