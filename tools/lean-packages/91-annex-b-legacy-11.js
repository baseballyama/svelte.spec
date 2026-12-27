#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-91-annex-b-legacy-11) for slot elements and slot
 * content (sec-legacy-slots) from the Lean model `svelte-model slot-content`
 * (formal/lean/SvelteRender/Pkg91AnnexBLegacy11*.lean), whose definitions the theorems of the package are
 * about: which children of a component element a slot element renders, and where; fallback content; the
 * instances of the content and their state; the scope of the content and the slot props; forwarding; slot
 * elements in a shadow root; the two modes; and the server output.
 *
 * Every expected value is one of the model: the HTML after the mount and after each click, for each click
 * which elements of the document are elements that existed before it (`kept`: their former positions, -1 for a
 * new element), and the server output. Each test also runs with hydration.
 *
 * The tests named `defect-*` fail in the reference (expected failures, Annex F).
 *
 * Not in the tests: whether a comment that is the only content is itself rendered
 * (implementation-defined, sec-annex-e-markup); a slot whose content renders nothing (implementation-defined, sec-annex-e-legacy), and
 * `let:` directives together with `slot="default"`, which the reference does not support (the note of
 * sec-let-directive-scoping; package 91-annex-b-legacy-12).
 *
 * The abstract syntax of a template is that of `svelte/compiler` `parse`: only the parser is taken from the
 * reference.
 *
 *   node tools/lean-packages/91-annex-b-legacy-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-91-annex-b-legacy-11';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * A component: the names of its props, the variables of its script, and its template. A case has the components
 * `main` (the root) and others by name; `runes` are the names of those in runes mode.
 * @typedef {{ props?: string[], state?: Record<string, string>, template: string }} Comp
 * @typedef {{ name: string, spec: string[], description: string, comps: Record<string, Comp | string>, runes?: string[], preserve?: boolean, clicks?: number[] }} Case
 */

/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;
/** @type {Comp} */
const Counter = { props: ['label'], state: { n: '0' }, template: `<i>{label}{n}${button('n += 1', '+')}</i>` };

/** @type {Case[]} */
const cases = [
	// ---- which content, and where ----
	{
		name: 'default-content', spec: ['legacy.slot.default', 'legacy.slot.named', 'legacy.slot.attribute', 'legacy.slot.content-scope', 'legacy.slot.server'],
		description: 'the default slot renders the children without a slot attribute, in order, between the nodes around the slot element; the other children are rendered at the slot of their name or, without one, nowhere',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child>one<p slot="x">x{a}</p>{a}<b>two</b><p slot="unused">unused</p>{#if a}<u>{a}</u>{/if}</Child>${button("a = 'b'")}` },
			Child: `<section>[<slot />]</section><em>(<slot name="x" />)</em>`
		},
		clicks: [0]
	},
	{
		name: 'named-places', spec: ['legacy.slot.named', 'legacy.slot.multiple', 'legacy.fragment.slot'],
		description: 'slot elements with names in elements, branches and items render the content for their name, whatever the order of the children; names differ by case',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><p slot="y">y{a}</p><svelte:fragment slot="X">upper</svelte:fragment><b slot="x">x{a}</b></Child>${button("a = 'b'")}` },
			Child: { state: { on: 'true' }, template: `<div><slot name="x" />{#if on}<slot name="y" />{:else}<slot name="x" />{/if}</div>{#each [1, 2] as i}<li>{i}<slot name="X" /></li>{/each}${button('on = !on')}` }
		},
		clicks: [1, 0, 0]
	},
	{
		name: 'slot-default-attribute', spec: ['legacy.slot.attribute', 'legacy.slot-attr.rendered'],
		description: 'slot="default" puts a child in the default slot, among white space and children of other slots',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child>\n\t<p slot="default">{a}</p>\n\t<b slot="x">x</b>\n</Child>${button("a = 'b'")}` },
			Child: `<div><slot>none</slot></div><slot name="x">none</slot>`
		},
		clicks: [0]
	},
	{
		name: 'attribute-kinds', spec: ['legacy.slot.attribute', 'legacy.slot.attribute-component', 'legacy.fragment.slot', 'legacy.slot.forward'],
		description: 'an element, a component, a svelte:component, a svelte:fragment and a slot element with a slot attribute belong to the slot of that name',
		comps: {
			main: `<Mid />`,
			Mid: `<Child><b slot="a">b</b><Leaf slot="b" /><svelte:component this={Leaf} slot="c" /><svelte:fragment slot="d">fragment</svelte:fragment><slot slot="e">forwarded</slot></Child>`,
			Child: `[a<slot name="a" />][b<slot name="b" />][c<slot name="c" />][d<slot name="d" />][e<slot name="e" />][<slot />]`,
			Leaf: { props: ['slot'], template: `<i>leaf {slot}</i>` }
		}
	},
	// ---- fallback content and comments ----
	{
		name: 'fallback', spec: ['legacy.slot.fallback', 'legacy.slot.server'],
		description: 'without content the fallback content is rendered, in the scope of the child, for no children, white space, and children of other slots; content for one slot leaves the fallback of the others',
		comps: {
			main: `<Child /><Child> \n\t </Child><Child>\n\t<p slot="x">x</p>\n</Child><Child>d</Child>`,
			Child: { state: { n: '0' }, template: `<div><slot>f{n}${button('n += 1')}</slot>|<slot name="x"><u>fx{n}</u></slot>|<slot name="y" /></div>` }
		},
		clicks: [0, 1, 2, 0]
	},
	{
		name: 'fallback-invisible-content', spec: ['legacy.slot.fallback'],
		description: 'content whose nodes show nothing now, an empty expression, a branch that is not taken or an empty collection, is content: the fallback content is not rendered',
		comps: {
			main: { state: { e: "''", l: '[]' }, template: `<Child>{e}</Child><Child>{#if e}yes{/if}</Child><Child>{#each l as x}{x}{/each}</Child><Child><svelte:fragment slot="x">{e}</svelte:fragment></Child>${button("e = 'now'")}${button('l = [1, 2]')}` },
			Child: `<p><slot>fallback</slot><slot name="x">fx</slot></p>`
		},
		clicks: [0, 1]
	},
	{
		name: 'comments-dropped', spec: ['legacy.slot.comments', 'legacy.slot.fallback'],
		description: 'without preserveComments, a comment does not make the default slot present, alone or among white space and children of other slots',
		comps: {
			main: `<Child><!-- c --></Child><Child>\n\t<!-- c -->\n\t<b slot="x">x</b>\n</Child><Child><!-- c -->d</Child>`,
			Child: `<p><slot>fallback</slot><slot name="x">fx</slot></p>`
		}
	},
	{
		name: 'comments-preserved', spec: ['legacy.slot.comments'], preserve: true,
		description: 'with preserveComments, a comment makes the default slot present, alone or before a child of another slot, and no other slot, and is rendered in its place among other nodes',
		comps: {
			main: `<Child><!-- lone --></Child><Child><!-- lone --><b slot="x">x</b></Child><Child><!-- kept 1 -->c<!-- kept 2 --><b slot="x">x</b>d<!-- kept 3 --></Child><Child><b slot="x">x</b></Child>`,
			Child: `<p><slot>fallback</slot><slot name="x">fx</slot></p>`
		}
	},
	{
		name: 'white-space-content', spec: ['legacy.slot.fallback'],
		description: 'only the white space of templates is no content: a no-break space is, and so is white space of an expression',
		comps: {
			main: `<Child>&nbsp;</Child><Child>{' '}</Child><Child>\t\n</Child>`,
			Child: `<p><slot><b>fallback</b></slot></p>`
		}
	},
	// ---- instances ----
	{
		name: 'instances', spec: ['legacy.slot.multiple', 'legacy.slot.default'],
		description: 'two slot elements of one name and one in each item of an each block have content with its own elements and state; a change in one keeps the others, and a change in the parent updates all',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><Counter label={a} /></Child>${button("a = 'b'", 'a')}` },
			Child: { state: { l: '[1, 2]' }, template: `<p><slot /></p><slot />{#each l as x}<li>{x}<slot /></li>{/each}${button('l = [1, 2, 3]', 'more')}${button('l = [5]', 'less')}` },
			Counter
		},
		clicks: [1, 3, 0, 4, 4, 7, 6, 2]
	},
	{
		name: 'instances-toggled', spec: ['legacy.slot.multiple', 'legacy.slot.fallback'],
		description: 'a slot element in a branch makes new content with new state each time the branch is created, also in fallback content',
		comps: {
			main: `<Child><Counter label="c" /></Child><Child />`,
			Child: { state: { on: 'true' }, template: `{#if on}<p><slot><Counter label="f" /></slot></p>{/if}${button('on = !on', 'on')}` },
			Counter
		},
		clicks: [0, 2, 1, 1, 0, 2, 2]
	},
	// ---- scope ----
	{
		name: 'content-scope', spec: ['legacy.slot.content-scope'],
		description: 'names in slot content are those of the parent, also when the child has the same names, and its handlers assign the variables of the parent',
		comps: {
			main: { state: { a: "'parent'", n: '1' }, template: `<Child>{a}{n}${button('n += 1')}<svelte:fragment slot="x">{a}{#if n > 1}{n}{/if}</svelte:fragment></Child>` },
			Child: { state: { a: "'child'", n: '100' }, template: `<p>{a}{n}<slot /></p>${button("n += 100; a = 'changed'")}{#each ['item'] as a}<slot name="x" />{/each}` }
		},
		clicks: [0, 1, 0]
	},
	{
		name: 'content-scope-blocks', spec: ['legacy.slot.content-scope', 'legacy.slot.multiple'],
		description: 'the content of a component element in an each block of the parent reads the item, and follows it when the collection changes',
		comps: {
			main: { state: { l: "['a', 'b']", k: "'k'" }, template: `{#each l as x}<Child>{x}{k}<b slot="s">{x}</b></Child>{/each}${button("l = ['c', 'd', 'e']")}${button("k = 'K'")}` },
			Child: { state: { x: "'own'" }, template: `<p><slot />{x}<slot name="s" /></p>` }
		},
		clicks: [0, 1]
	},
	{
		name: 'content-nested', spec: ['legacy.slot.content-scope', 'legacy.slot.props', 'legacy.slot.default'],
		description: 'component elements in slot content have slot content of their own, which sees the let: names around it, the innermost first',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child let:v let:w={outer}>{v}{outer}<Child let:v>{v}{outer}{a}</Child></Child>${button("a = 'b'")}` },
			Child: { state: { n: '0' }, template: `<div><slot v={'v' + n} w={'w' + n} />${button('n += 1')}</div>` }
		},
		clicks: [1, 0, 2]
	},
	// ---- slot props ----
	{
		name: 'slot-props', spec: ['legacy.slot.props', 'legacy.slot.server'],
		description: 'the slot props are the attributes other than name and slot; a name that no attribute has is undefined',
		comps: {
			main: `<Mid />`,
			Mid: `<Child let:a let:b={c} let:name={n} let:none>[{a}|{c}|{n}|{none}]<svelte:fragment slot="x" let:a let:name={n} let:slot={s}>[{a}|{n}|{s}]</svelte:fragment></Child>`,
			Child: { state: { v: "'v'" }, template: `<slot a="text" b={v + 1} /><slot name="x" a={v} /><Leaf><slot name="x" slot="y" a="forwarded" /></Leaf>` },
			Leaf: `<slot name="y" a="leaf" />`
		}
	},
	{
		name: 'slot-props-names', spec: ['legacy.slot.props'],
		description: 'a slot attribute of a slot element is no slot prop where the slot element does not forward a slot, and neither is name; a spread attribute can give both',
		comps: {
			main: `<Child><svelte:fragment slot="x" let:slot={s} let:name={n} let:a>[{s}|{n}|{a}]</svelte:fragment></Child>`,
			Child: { state: { o: "{ slot: 'os', name: 'on' }" }, template: `<p><slot name="x" slot="q" a="1" /></p><p><slot name="x" slot="q" a="2" {...o} /></p>${button('o = {}')}` }
		},
		clicks: [0]
	},
	{
		name: 'slot-props-elements', spec: ['legacy.slot.props', 'legacy.slot.props-reactive', 'legacy.slot.multiple'],
		description: 'elements for a named slot read its slot props in their attributes and content, for each slot element of that name separately',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><p slot="x" let:v let:w={z} title={v}>{v}{a}<b>{z}</b></p></Child>${button("a = 'b'")}` },
			Child: { state: { n: '1', m: '10' }, template: `<slot name="x" v={n} w="w" /><slot name="x" v={m} w={n + m} />${button('n += 1')}${button('m += 1')}` }
		},
		clicks: [0, 1, 2]
	},
	{
		name: 'slot-props-spread', spec: ['legacy.slot.props', 'legacy.slot.props-reactive'],
		description: 'the properties of spread attributes are slot props, and win over attributes with the same name before and after them; the last spread attribute wins, and an attribute shows again when no spread attribute has its property',
		comps: {
			main: `<Child let:a let:b let:c let:name={n}>[{a}|{b}|{c}|{n}]</Child>`,
			Child: { state: { o: "{ a: 'oa', b: 'ob', name: 'on' }", u: "{ b: 'ub', c: 'uc' }" }, template: `<slot a="1" {...o} {...u} b="2" c="3" />${button("u = { c: 'c2' }")}${button("o = { b: 'b3' }")}${button('u = {}')}` }
		},
		clicks: [0, 1, 2]
	},
	{
		name: 'slot-props-reactive', spec: ['legacy.slot.props-reactive', 'legacy.slot.props'],
		description: 'every use of a slot prop in the content follows its value: text, tests, collections, attributes, props of components and slot props passed on',
		comps: {
			main: `<Child let:v let:l>{v}{#if v > 1}<b>{v}</b>{/if}{#each l as x}<i>{x}{v}</i>{/each}<p title={v}>p</p><Counter label={v} /><Leaf let:w><u>{v}{w}</u></Leaf></Child>`,
			Child: { state: { n: '1' }, template: `<div><slot v={n} l={[n, 'k']} /></div>${button('n += 1', 'n')}` },
			Leaf: { state: { m: "'m'" }, template: `<slot w={m} />${button("m = 'M'", 'm')}` },
			Counter
		},
		clicks: [0, 2, 1]
	},
	{
		name: 'slot-props-items', spec: ['legacy.slot.props-reactive', 'legacy.slot.multiple'],
		description: 'each rendering of the content in an each block has the slot props of its own item, and keeps its state when the items change',
		comps: {
			main: `<Child let:x><Counter label={x} /></Child>`,
			Child: { state: { l: "['a', 'b']" }, template: `{#each l as x}<li><slot {x} /></li>{/each}${button("l = ['c', 'd', 'e']")}` },
			Counter
		},
		clicks: [1, 2, 0]
	},
	// ---- forwarding ----
	{
		name: 'forward', spec: ['legacy.slot.forward', 'legacy.slot.server'],
		description: 'a slot element with a slot attribute passes the content that the enclosing component received for its own name, in the scope of the outermost parent, or its fallback content in the scope of the enclosing component',
		comps: {
			main: { state: { a: "'main'" }, template: `<Mid><b slot="x">{a}</b>default {a}</Mid><Mid /><Mid><b slot="y">not y</b></Mid>${button("a = 'changed'")}` },
			Mid: { state: { a: "'mid'" }, template: `<Leaf><slot name="x" slot="y">fallback {a}</slot><slot slot="z">z {a}</slot></Leaf>${button("a = 'Mid'")}` },
			Leaf: { state: { a: "'leaf'" }, template: `<p><slot name="y">leaf {a}</slot>|<slot name="z" />|<slot>{a}</slot></p>` }
		},
		clicks: [3, 1]
	},
	{
		name: 'forward-chain', spec: ['legacy.slot.forward', 'legacy.slot.props', 'legacy.slot.props-reactive', 'legacy.slot.default'],
		description: 'content is forwarded through two components under different names, and slot props are passed back through let: directives of the forwarding slot elements',
		comps: {
			main: `<A><svelte:fragment slot="one" let:v><b>{v}</b></svelte:fragment></A>`,
			A: `<B><slot name="one" slot="two" let:v v={'A' + v} /></B>`,
			B: `<Leaf let:v><slot name="two" {v} /></Leaf>`,
			Leaf: { state: { n: '0' }, template: `<p><slot v={'L' + n} /></p>${button('n += 1')}` }
		},
		clicks: [0]
	},
	{
		name: 'passed-on', spec: ['legacy.slot.default', 'legacy.slot.named', 'legacy.slot.fallback', 'legacy.slot.multiple', 'legacy.slot.content-scope', 'legacy.slot.server'],
		description: 'slot elements in the slot content that a component passes to another one, at any depth, render the content that the component itself received, or their fallback content, for each time that content is rendered',
		comps: {
			main: { state: { a: "'main'" }, template: `<Mid><b slot="x">{a}</b><Counter label={a} /></Mid><Mid />${button("a = 'changed'")}` },
			Mid: { state: { a: "'mid'" }, template: `<Leaf><p><slot>none {a}</slot></p>{#if a}<slot name="x"><i>fx {a}</i></slot>{/if}<Leaf><slot name="x" /></Leaf><slot slot="z" /></Leaf>${button("a = 'Mid'")}` },
			Leaf: { state: { a: "'leaf'" }, template: `<div><slot />{#each [1, 2] as x}<slot name="z">fz</slot>{/each}{a}</div>` },
			Counter
		},
		clicks: [0, 1, 3, 4, 5]
	},
	// ---- shadow root ----
	{
		name: 'shadowroot', spec: ['legacy.slot.shadowroot', 'legacy.slot.named'],
		description: 'slot elements at any depth inside an element with shadowrootmode, in elements, branches and slot content, are regular slot elements with their attributes and content; those outside render the content',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><b slot="x">{a}</b>d{a}</Child>${button("a = 'b'")}` },
			Child: { state: { n: "'n'" }, template: `<div shadowrootmode="open"><slot name="x">own {n}</slot><p><slot></slot>{#if n}<slot name={n}></slot>{/if}<Leaf><slot name="x"></slot></Leaf></p></div><slot name="x" /><slot />` },
			Leaf: `<i><slot /></i>`
		},
		clicks: [0]
	},
	// ---- elements, components and fragments ----
	{
		name: 'slot-attribute-rendered', spec: ['legacy.slot-attr.rendered', 'legacy.slot.attribute'],
		description: 'an element passed to a slot keeps its slot attribute, with its other attributes and content, wherever it is rendered',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><p title={a} slot="x" lang="en">{a}</p><custom-e slot="y"></custom-e></Child>${button("a = 'b'")}` },
			Child: `<div><slot name="x" /></div><slot name="y" /><slot name="x" />`
		},
		clicks: [0]
	},
	{
		name: 'component-in-slot', spec: ['legacy.slot.attribute-component', 'legacy.slot.attribute'],
		description: 'a component with a slot attribute is the content of that slot and gets slot as a prop with its other props, and can use the slot props of that slot in its attributes and its own content',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><Leaf slot="x" label={a} /><Leaf slot="y" let:v label={v}>in {v}</Leaf></Child>${button("a = 'b'")}` },
			Child: { state: { n: '1' }, template: `<p><slot name="x" /></p><slot name="y" v={n} /><u><slot>none</slot></u>${button('n += 1')}` },
			Leaf: { props: ['slot', 'label'], template: `<i>{slot}:{label}<slot>-</slot></i>` }
		},
		clicks: [1, 0]
	},
	{
		name: 'component-in-slot-spread', spec: ['legacy.slot.attribute-component'],
		description: 'the slot prop of a component with a slot attribute is the text of the attribute unless a later spread attribute has a property slot; the spread attribute does not change the slot that the component belongs to',
		comps: {
			main: { state: { o: "{ label: 'o' }" }, template: `<Child><Leaf {...o} slot="x" /><Leaf slot="y" {...o} /></Child>${button("o = { slot: 'z', label: 'p' }")}` },
			Child: `<p><slot name="x" /></p><u><slot name="y" /></u><slot name="z">none</slot>`,
			Leaf: { props: ['slot', 'label'], template: `<i>{slot}:{label}</i>` }
		},
		clicks: [0]
	},
	{
		name: 'self-in-slot', spec: ['legacy.slot.attribute-component', 'legacy.slot.content-scope'],
		description: 'svelte:self takes slot content, and is slot content with a slot attribute; each level of the recursion has its own scope',
		comps: {
			main: `<Tree depth={2}>root</Tree>`,
			Tree: { props: ['depth', 'slot'], state: { n: '0' }, template: `<div>{depth}{slot}{n}<slot />{#if depth > 0}<svelte:self depth={depth - 1}>from {depth} {n}</svelte:self><Box><svelte:self slot="x" depth={0}>boxed {n}</svelte:self></Box>{/if}${button('n += 1')}</div>` },
			Box: `<b><slot name="x">empty</slot></b>`
		},
		clicks: [0, 4]
	},
	{
		name: 'fragment-slot', spec: ['legacy.fragment.slot', 'legacy.slot.multiple'],
		description: 'a svelte:fragment with a slot attribute passes several nodes without an element, blocks and components among them, and its other attributes are ignored',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child><svelte:fragment slot="x" title="ignored">t{a}<b>b</b>{#if a}<i>{a}</i>{/if}<Counter label="c" /></svelte:fragment>rest</Child>${button("a = 'b'")}` },
			Child: `<p><slot name="x">fallback</slot></p><u><slot /></u><slot name="x" />`,
			Counter
		},
		clicks: [1, 2]
	},
	{
		name: 'fragment-default', spec: ['legacy.fragment.default', 'legacy.slot.props-reactive', 'legacy.slot.content-scope'],
		description: 'a svelte:fragment without a slot attribute is default content without an element, beside a child of another slot, and its let: directives receive the slot props of the slot element that renders it, in the scope of the parent',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Child>\n\t<svelte:fragment let:u let:w={z}>{v}<b>{u}{z}</b></svelte:fragment>\n\t<b slot="x">{v}</b>\n</Child>${button("v = 'changed'")}` },
			Child: { state: { n: '1' }, template: `<p><slot u={n} w="w1">none</slot></p><p><slot u={n + 10} /></p><slot name="x" />${button('n += 1')}` }
		},
		clicks: [0, 1]
	},
	// ---- the reference fails ----
	{
		name: 'defect-fragment-siblings', spec: ['legacy.fragment.default', 'legacy.slot.default'],
		description: 'a svelte:fragment without a slot attribute is rendered in its place among the other default content',
		comps: {
			main: { state: { a: "'a'" }, template: `<Child>{a}<svelte:fragment><b>b{a}</b></svelte:fragment><i>c{a}</i></Child>${button("a = 'A'")}` },
			Child: `<p><slot /></p>`
		},
		clicks: [0]
	},
	{
		name: 'defect-fragment-let-scope', spec: ['legacy.fragment.default', 'legacy.slot.content-scope'],
		description: 'the let: directives of a svelte:fragment apply to the fragment only: the nodes beside it see the names of the parent',
		comps: {
			main: { state: { v: "'parent'" }, template: `<Child><i>{v}</i><svelte:fragment let:v><b>{v}</b></svelte:fragment></Child>${button("v = 'changed'")}` },
			Child: `<p><slot v="slot prop" /></p>`
		},
		clicks: [0]
	},
	{
		name: 'defect-slot-attribute-expression', spec: ['legacy.slot.forward', 'legacy.slot-attr.slot-element'],
		description: 'a slot element whose slot attribute is an expression belongs to the default slot of the component element',
		comps: {
			main: `<Mid>content</Mid>`,
			Mid: { state: { n: "'x'" }, template: `<Leaf><slot slot={n} /></Leaf>` },
			Leaf: `<p><slot>none</slot></p><slot name="x" />`
		}
	}
];

// legacy.slot.runes-mode: one program in every combination of modes; the expected values are the same
const modes = {
	main: { state: { a: "'a'" }, template: `<Child let:v>{a}{v}<b slot="x">{a}</b><svelte:fragment slot="y" let:w>{w}<Counter label={w} /></svelte:fragment></Child><Child />${button("a = 'b'")}` },
	Child: { state: { n: '1' }, template: `<p><slot v={n}>fallback {n}</slot></p>{#each [1, 2] as i}<slot name="y" w={n + i} />{/each}<Leaf><slot name="x" slot="z">fx</slot></Leaf>${button('n += 1', 'n')}` },
	Leaf: `<u><slot name="z">leaf</slot></u>`,
	Counter
};
for (const [name, runes, what] of /** @type {[string, string[], string][]} */ ([
	['child', ['Child', 'Leaf', 'Counter'], 'components in runes mode with slot elements, in a legacy-mode parent'],
	['parent', ['main'], 'legacy-mode components with slot elements, in a runes-mode parent'],
	['both', ['main', 'Child', 'Leaf', 'Counter'], 'components in runes mode with slot elements, in a runes-mode parent']
]))
	cases.push({
		name: `modes-${name}`, spec: ['legacy.slot.runes-mode'], comps: modes, runes, clicks: [0, 2, 4],
		description: `${what}: content, fallback content, slot props and forwarding are as in legacy mode`
	});

// ... and the programs of other cases with every component in runes mode
for (const name of ['default-content', 'fallback', 'comments-dropped', 'instances', 'content-scope', 'slot-props-spread', 'slot-props-elements', 'forward-chain', 'passed-on', 'shadowroot', 'component-in-slot', 'fragment-slot', 'fragment-default']) {
	const c = /** @type {Case} */ (cases.find((c) => c.name === name));
	cases.push({
		...c, name: `runes-${name}`, spec: ['legacy.slot.runes-mode', ...c.spec], runes: Object.keys(c.comps),
		description: `in runes mode as in legacy mode: ${c.description}`
	});
}

// ---- the sources ---------------------------------------------------------------------------------
const comp = (/** @type {Comp | string} */ c) => (typeof c === 'string' ? { template: c } : c);

/** @param {Case} c @param {string} name */
function source(c, name) {
	const { props = [], state = {}, template } = comp(c.comps[name]);
	const runes = c.runes?.includes(name);
	const lines = [
		...Object.keys(c.comps).filter((n) => new RegExp(`<${n}\\b|this=\\{${n}\\}`).test(template)).map((n) => `import ${n} from './${n}.svelte';`),
		...(runes ? (props.length ? [`let { ${props.join(', ')} } = $props();`] : []) : props.map((p) => `export let ${p} = undefined;`)),
		...Object.entries(state).map(([n, e]) => `let ${n} = ${runes ? `$state(${e})` : e};`)
	];
	return `${runes ? '<svelte:options runes={true} />\n\n' : ''}${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${template}\n`;
}

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => {
	const names = Object.keys(c.comps);
	const uses = names.map((n, i) => /** @type {[string, number]} */ ([n, i]));
	return {
		comps: names.map((name, i) => {
			const { props = [], state = {}, template } = comp(c.comps[name]);
			return {
				runes: !!c.runes?.includes(name),
				props,
				state: Object.entries(state),
				fragment: convert(template, { filename: `${name}.svelte` }).component.fragment,
				uses: [...uses, ['svelte:self', i]]
			};
		}),
		preserve: !!c.preserve,
		clicks: c.clicks ?? []
	};
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['slot-content'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error || typeof r.server !== 'string') throw new Error(`${c.name}: ${q(r)}`);
	for (const s of r.steps) if (s.error) throw new Error(`${c.name}: ${s.error}`);
	const steps = r.steps;
	/** @type {string[]} */
	const body = [];
	if (c.preserve) {
		// comments are not in the comparison of HTML
		const comments = [...steps[0].html.matchAll(/<!--(.*?)-->/g)].map((m) => m[1]).filter((data) => data.includes('kept'));
		body.push(
			`const comments = [];`,
			`const walk = (node) => { for (const c of node.childNodes) c.nodeType === 8 ? comments.push(c.data) : walk(c); };`,
			`walk(target);`,
			`// the implementation may add comments of its own`,
			`assert.deepEqual(comments.filter((data) => data.includes('kept')), ${q(comments)});`
		);
	}
	if (steps.length > 1) {
		body.push(
			`const all = () => [...target.querySelectorAll('*')];`,
			`const click = (n, html, kept) => {`,
			`\tconst before = all();`,
			`\tflushSync(() => target.querySelectorAll('button')[n].click());`,
			`\tassert.htmlEqual(target.innerHTML, html);`,
			`\tassert.deepEqual(all().map((e) => before.indexOf(e)), kept);`,
			`};`
		);
		(c.clicks ?? []).forEach((n, i) => {
			const [old, now] = [steps[i], steps[i + 1]];
			body.push(`click(${n}, ${q(now.html)}, ${q(now.ids.map((/** @type {number} */ id) => old.ids.indexOf(id)))});`);
		});
	}
	for (const name of Object.keys(c.comps)) files.set(`${c.name}/${name}.svelte`, source(c, name));
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/91-annex-b-legacy-11.js from the Lean model \`slot-content\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.description[0].toUpperCase()}${c.description.slice(1)} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			(c.preserve ? `\tcompileOptions: { preserveComments: true },\n` : '') +
			`\thtml: ${q(steps[0].html)},\n\tssrHtml: ${q(r.server)}` +
			(body.length ? `,\n\ttest({ assert, target, flushSync }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n});\n` : `\n});\n`)
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: ${cases.length} tests`);
}
