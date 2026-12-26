#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-07) for the props that the
 * content of a component element gives (sec-snippets-children), for components, `svelte:component` and
 * `svelte:self`, from the Lean models.
 *
 * The expected DOM on mount and after each step is the one that `svelte-model snippet-props` computes
 * (formal/lean/SvelteRender/Pkg10TemplateTags07*.lean) for the templates below; in names-* it gives the
 * names of ComponentSnippetProps. Every case has the three kinds of component elements where they can
 * differ; `component-content` (15-components-05) has the finer cases of a component with a name:
 *
 * - named-*: snippet blocks as props, with arguments (snippet.props.named);
 * - children-*: the implicit content (snippet.props.children, snippet.props.children-reactive), also for
 *   render tags in blocks, snippets and the content of other components of the child;
 * - absent-*, comments-*: content that gives no prop (snippet.props.children-whitespace);
 * - explicit-*: a block named children with parameters (snippet.props.children-explicit);
 * - override-*: white space and comments that replace it (snippet.props.children-override);
 * - attribute-*: an attribute named children (snippet.props.children-attribute);
 * - shadowing-*, names-*: attributes, bindings and spread attributes with the name of a snippet block
 *   (snippet.props.shadowing-dynamic).
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text
 * (`svelte-model ast`). No white space is added to the templates, and the text of the DOM is compared
 * exactly on the client.
 *
 *   node tools/lean-packages/10-template-tags-07.js [--check]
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
const NAME = '90-formal-pkg-10-template-tags-07';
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
	named: 'snippet.props.named',
	content: 'snippet.props.children',
	live: 'snippet.props.children-reactive',
	absent: 'snippet.props.children-whitespace',
	explicit: 'snippet.props.children-explicit',
	attribute: 'snippet.props.children-attribute',
	override: 'snippet.props.children-override',
	shadowing: 'snippet.props.shadowing-dynamic'
};

/**
 * A component that renders its own instance with `svelte:self`, whose start tag and content are given;
 * the inner instance has `n` 0 and shows what it got with `view`.
 * @param {string} items @param {string} content @param {string} view @returns {Component}
 */
const self = (items, content, view) => ({
	props: { n: '1', a: "'a of Self'", children: null, row: null },
	template: `{#if n > 0}<svelte:self n={n - 1}${items && ' '}${items}>${content}</svelte:self>{:else}${view}{/if}`
});
const SHOW = 'row[{@render row?.(1, n)}] children[{@render children?.()}]';
const IS = "{children === undefined ? 'none' : 'passed'}";

/** @type {Case[]} */
const cases = [
	{
		name: 'named-forms',
		spec: [PROPS.named],
		description: 'A direct snippet block of a component, svelte:component or svelte:self element is the prop of its name, with its parameters, in the scope of the element; a nested block is not',
		state: { a: '1' },
		steps: [{ a: '2' }],
		main:
			`{#each ['u'] as x}<Slots>{#snippet row(i, s)}<b>{i}{s}{a}{x}</b>{/snippet}{#snippet head()}h{x}{/snippet}</Slots>` +
			`<svelte:component this={ Slots }>{#snippet row(i, s)}<b>{i}{s}{a}{x}</b>{/snippet}{#snippet head()}{@render row(0, 'h')}{/snippet}</svelte:component>{/each}` +
			`<svelte:component this={Slots}><p>{#snippet row(i, s)}nested {i}{s}{/snippet}{@render row(5, 'n')}</p></svelte:component><Self a={a} />`,
		components: { Slots: SLOTS, Self: self('', '{#snippet row(i, m)}({i}{m}{n}{a}){/snippet}', SHOW) }
	},
	{
		name: 'children-forms',
		spec: [PROPS.content, PROPS.live],
		description: 'The content of a component, svelte:component or svelte:self element is the children prop: a snippet that renders the content with its inner white space, in the scope of the element, updated with the state of the parent',
		state: { a: "'x'", xs: '[1]' },
		steps: [{ a: "'y'" }, { xs: '[2, 3]' }, { a: "'z'", xs: '[]' }],
		main:
			`<Frame> <b>{a}</b> <i>1</i> {a} </Frame><svelte:component this={Frame}>{#each xs as v}<b>{v}{a}</b>{:else}none {a}{/each}{#snippet row()}r{a}{/snippet}</svelte:component>` +
			`<Self {a} /><Frame><svelte:component this={Frame}>{a}</svelte:component></Frame>`,
		components: {
			Frame: {
				props: { children: null, a: "'a of the child'", row: null },
				template: `<p>{a}</p>before {@render children()} between <u>{@render children()}</u>{@render row?.()} after`
			},
			Self: self('', '<b>{n}</b> {a}', '{n}:{@render children()}')
		}
	},
	{
		name: 'children-anywhere',
		spec: [PROPS.live, PROPS.content],
		description: 'A render tag of the implicit content in a block, a snippet or the content of another component of the child renders it in the scope of the parent, also where the child has the names of the parent, and follows its state',
		state: { a: "'x'", xs: '[1, 2]', on: 'true' },
		steps: [{ a: "'y'" }, { xs: '[3]', a: "'z'" }, { on: 'false', a: "'v'" }, { on: 'true', a: "'w'" }],
		main:
			`{#each xs as v}<Deep {on} {xs}><b>{v}{a}</b>{#if on}!{/if}</Deep>{/each}` +
			`<svelte:component this={Deep} {on} {xs}>{a}</svelte:component>`,
		components: {
			Deep: {
				props: { on: null, xs: null, children: null, a: "'a of the child'" },
				uses: ['Box'],
				template:
					`{#if on}<p>{a}{@render children()}</p>{/if}{#each xs as v}({v}{@render children()}){/each}` +
					`<Box>{@render children()}{a}</Box>{#snippet s(a)}[{a}{@render children()}]{/snippet}{@render s('s')}`
			},
			Box: { props: { children: null }, template: '<u>{@render children()}</u>' }
		}
	},
	{
		name: 'absent-kinds',
		spec: [PROPS.absent],
		description: 'White space, comments, other snippet blocks and nodes for a named slot give no children prop to a component, svelte:component or svelte:self element; one other node next to them does',
		main:
			`<Has n="comment"> <!-- c --> </Has><Has n="element"> <p slot="s">p</p></Has><Has n="dynamic element"><svelte:element this={'p'} slot="s">p</svelte:element></Has>` +
			`<Has n="component"><Has n="inner" slot="s" /></Has><Has n="dynamic component"><svelte:component this={Has} n="inner" slot="s" /></Has><Has n="in a block">{#if true}<p>p</p>{/if}<p slot="s">p</p></Has><Has n="fragment"><svelte:fragment slot="s">f</svelte:fragment></Has>` +
			`<Has n="all">&#32;\n<!-- c -->{#snippet row()}r{/snippet}<p slot="s">p</p>\t<b slot="t">b</b></Has><Has n="with text"><p slot="s">p</p>t</Has>` +
			`<Has n="with U+00A0"><!-- c --><p slot="s">p</p>&nbsp;</Has><svelte:component this={Has} n="svelte:component"> <!-- c -->{#snippet row()}r{/snippet}<p slot="s">p</p></svelte:component>` +
			`<svelte:component this={Has} n="svelte:component with a tag"> {@const q = 1} </svelte:component><Self />`,
		components: { Has: HAS, Self: self('', ' <!-- c --> {#snippet row()}r{/snippet}<p slot="s">p</p>', IS) }
	},
	{
		name: 'default-slot',
		spec: ['component.props.children'],
		description: 'An element with slot="default" is content, which is the children prop',
		main: `<Has n="named"><p slot="s">p</p></Has><Has n="default"><p slot="default">p</p></Has>`,
		components: { Has: HAS }
	},
	{
		name: 'comments-option',
		spec: [PROPS.absent, PROPS.content],
		description: 'With the preserveComments option a comment is content and gives the children prop, next to white space, snippet blocks and nodes for a named slot too; without a comment these give none',
		options: { preserveComments: true },
		main:
			`<Has n="comment"><!-- c --></Has><Has n="in white space"> <!-- c --> </Has><Has n="white space"> </Has><Has n="snippet block">{#snippet row()}r{/snippet}</Has>` +
			`<Has n="with a snippet block">{#snippet row()}r{/snippet}<!-- c --></Has><Has n="with a slot"><p slot="s">p</p><!-- c --></Has><Has n="slot"><p slot="s">p</p> </Has>` +
			`<svelte:component this={Has} n="svelte:component"><!-- c --></svelte:component><Slots>a <!-- c --> b</Slots><Self />`,
		components: { Has: HAS, Slots: SLOTS, Self: self('', '<!-- c -->', IS) }
	},
	{
		name: 'explicit-arguments',
		spec: [PROPS.explicit],
		description: 'A snippet block named children is the children prop and gets the arguments of each render tag of the child, which stay current, for a component, svelte:component and svelte:self; white space and comments next to it do not matter',
		state: { a: "'p'", k: '1' },
		steps: [{ k: '2' }, { a: "'q'" }],
		main:
			`<Args {k}> {#snippet children(i, { t }, z = 'default')}<b>{i}{t}{z}{a}</b>{/snippet} <!-- c --></Args>` +
			`<svelte:component this={Args} {k}>{#snippet children(i, o)}{i}{o.t}{a}{/snippet}\n</svelte:component><Self {a} />`,
		components: {
			Args: { props: { k: null, children: null }, template: `{@render children(k, { t: 'one' })}|{@render children(k + 1, { t: k }, 'given')}` },
			Self: self('', ' {#snippet children(i)}{i}{n}{a}{/snippet} ', `{@render children('i')}`)
		}
	},
	{
		name: 'override-comment',
		spec: [PROPS.override],
		description: 'With the preserveComments option, a comment next to a snippet block named children is passed in place of the block, for a component, svelte:component and svelte:self; white space alone is not',
		options: { preserveComments: true },
		main:
			`<Slots><!-- c -->{#snippet children()}block{/snippet}</Slots><Slots> {#snippet children()}block{/snippet} </Slots><Slots><!-- c -->{#snippet children()}block{/snippet}{#snippet head()}head{/snippet}</Slots>` +
			`<svelte:component this={Slots}>{#snippet children()}block{/snippet}<!-- c --></svelte:component><Self />`,
		components: { Slots: SLOTS, Self: self('', '<!-- c -->{#snippet children()}block{/snippet}{#snippet row(i)}{i}{/snippet}', SHOW) }
	},
	{
		name: 'override-white-space',
		spec: [PROPS.override],
		description: 'With the preserveWhitespace option, white space next to a snippet block named children is passed in place of the block, for svelte:component and svelte:self; a comment is not',
		options: { preserveWhitespace: true },
		main:
			`<svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component><svelte:component this={Slots}><!-- c -->{#snippet children()}block{/snippet}</svelte:component><Self />`,
		components: { Slots: SLOTS, Self: self('', '   {#snippet children()}block{/snippet}', SHOW) }
	},
	{
		name: 'override-pre',
		spec: [PROPS.override],
		description: 'Inside a pre element, at any depth, white space next to a snippet block named children is passed in place of the block; outside of it the block is passed',
		main:
			`<pre><b>{#if true}<Slots>  {#snippet children()}block{/snippet}</Slots>{/if}</b><svelte:component this={Slots}> {#snippet children()}block{/snippet}</svelte:component></pre>` +
			`<Slots>  {#snippet children()}block{/snippet}</Slots>`,
		components: { Slots: SLOTS }
	},
	{
		name: 'override-options-element',
		spec: [PROPS.override, PROPS.absent],
		description: 'With <svelte:options preserveWhitespace /> white space is content of the component elements of this component, in place of a snippet block named children, and not of those of another component',
		head: '<svelte:options preserveWhitespace />',
		main:
			`<svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component><svelte:component this={Slots}><!-- c -->{#snippet children()}block{/snippet}</svelte:component>` +
			`<svelte:component this={Has} n="white space"> </svelte:component><Has n="slot"><p slot="s">p</p> </Has><Has n="slot only"><p slot="s">p</p></Has><Other />`,
		components: {
			Slots: SLOTS,
			Has: HAS,
			Other: { uses: ['Has', 'Slots'], template: `<Has n="other"> </Has><Slots> {#snippet children()}block{/snippet}</Slots>` }
		}
	},
	{
		name: 'override-pre-nested',
		spec: [PROPS.override, PROPS.absent],
		description: 'White space is preserved in a snippet block, an each block and the content of a component inside a pre element, and in no element of the child that a pre element contains',
		main:
			`<pre>{#snippet s()}<Slots> {#snippet children()}block{/snippet}</Slots>{/snippet}{@render s()}{#each [1] as v}<Has n="each"> </Has>{/each}` +
			`<Slots><svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component></Slots><Other /></pre>`,
		components: {
			Slots: SLOTS,
			Has: HAS,
			Other: { uses: ['Has', 'Slots'], template: `<Has n="other"> </Has><Slots> {#snippet children()}block{/snippet}</Slots>` }
		}
	},
	{
		name: 'attribute-forms',
		spec: [PROPS.attribute],
		description: 'With an attribute named children, its value is the children prop of a component, svelte:component or svelte:self element, and not the content, also when it becomes undefined',
		state: { a: "'value'" },
		steps: [{ a: 'undefined' }, { a: "'again'" }],
		main:
			`<Value n="component" children={a}>content</Value><svelte:component this={Value} n="svelte:component" children={a}><b>content</b>{#snippet row()}r{/snippet}</svelte:component>` +
			`<svelte:component this={Value} n="text" children="t">content</svelte:component><Self {a} />`,
		components: { Value: VALUE, Self: self('children={a}', 'content', '{children}') }
	},
	{
		name: 'shadowing-forms',
		spec: [PROPS.shadowing],
		description: 'A snippet block of svelte:component or svelte:self replaces an attribute of the same name in every form, before and after an update of the attribute',
		state: { a: "'value'", row: "'short'" },
		steps: [{ a: 'undefined', row: 'null' }, { a: "'again'" }],
		main:
			`<svelte:component this={Slots} row={a}>{#snippet row(i)}block {i}{a}{/snippet}</svelte:component><svelte:component row="text" this={Slots}>{#snippet row()}block{/snippet}content</svelte:component>` +
			`<svelte:component this={Slots} {row} head>{#snippet row()}block{/snippet}{#snippet head()}head{/snippet}</svelte:component>` +
			`<svelte:component this={Slots} children={a}> {#snippet children()}block{/snippet}</svelte:component><Self {a} />`,
		components: { Slots: SLOTS, Self: self('row={a} children="text"', '{#snippet row(i)}block {i}{a}{/snippet}{#snippet children()}children{/snippet}', SHOW) }
	},
	{
		name: 'shadowing-children-preserved',
		spec: [PROPS.shadowing],
		description: 'An attribute and a snippet block named children: the snippet block is the prop, also next to white space and comments that are preserved, because the attribute keeps the content from being passed',
		options: { preserveWhitespace: true, preserveComments: true },
		main: `<svelte:component this={Slots} children="text"> <!-- c -->{#snippet children()}block{/snippet}</svelte:component><Self />`,
		components: { Slots: SLOTS, Self: self('children="text"', ' {#snippet children()}block{/snippet}', SHOW) }
	}
];

/**
 * The names of the props that the content gives next to spread attributes and bindings: whether the
 * child gets its `children` and `row` from the content or from the start tag.
 */
const NAMES = {
	name: 'names-spread',
	spec: [PROPS.shadowing, PROPS.named, PROPS.content, PROPS.attribute],
	description: 'Next to spread attributes and bindings of svelte:component, before or after them, the content and the snippet blocks give the props of their names; the start tag gives the others',
	elements: [
		'<svelte:component this={Pick} {...o} />',
		'<svelte:component this={Pick} {...o}>content</svelte:component>',
		'<svelte:component this={Pick} {...o}>{#snippet row()}content{/snippet} <!-- c --></svelte:component>',
		'<svelte:component this={Pick} row="attribute" {...o}>{#snippet row()}content{/snippet}content</svelte:component>',
		'<svelte:component this={Pick} {...o} bind:row={bound}>{#snippet row()}content{/snippet}</svelte:component>',
		'<svelte:component this={Pick} bind:children={bound} {...o}>{#snippet children()}content{/snippet}</svelte:component>',
		'<svelte:component this={Pick} bind:children={bound}>content</svelte:component>',
		'<svelte:component this={Pick} {...o} children="attribute">content{#snippet row()}content{/snippet}</svelte:component>'
	],
	child: `<script>\n\tlet { children = $bindable(), row = $bindable() } = $props();\n</script>\n\n<i>{typeof children === 'string' ? 'start tag' : typeof children}, {typeof row === 'string' ? 'start tag' : typeof row}</i>\n`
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
const named = (template, components) => Object.keys(components).filter((n) => new RegExp(`<${n}\\b|this=\\{ ?${n}\\b`).test(template));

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
	return { element: element.e, preserveWhitespace: false, preserveComments: false };
});
/** @type {any[]} */
const answers = JSON.parse(execFileSync(BIN, ['snippet-props'], { input: JSON.stringify([...programs, ...startTags]), encoding: 'utf8', maxBuffer: 1 << 28 }));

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
		`// Generated by tools/lean-packages/10-template-tags-07.js from the Lean model\n` +
		`// (formal/lean/SvelteRender, Annex D, \`snippet-props\`). Do not edit: regenerate.\n` +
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
	const expected = answers.slice(cases.length).map((/** @type {any} */ a, /** @type {number} */ i) => {
		if (a.error) throw new Error(`${NAMES.name}: ${JSON.stringify(a.error)}`);
		const start = ['children', 'row'].map((n) => new RegExp(`\\.\\.o\\}|\\b${n}=`).test(NAMES.elements[i].split('>')[0]));
		return `<i>${['children', 'row'].map((n, k) => (a.names.includes(n) ? 'function' : start[k] ? 'start tag' : 'undefined')).join(', ')}</i>`;
	});
	files.set(`${NAMES.name}/main.svelte`, mainSource(NAMES.elements.join(''), ['Pick'], [`const o = { children: 'spread', row: 'spread' };`, `let bound = $state('bound');`]));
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
