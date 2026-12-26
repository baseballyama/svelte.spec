#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-06) for the template that the selector analysis
 * works on (sec-css-analysis-template) and for the elements that scoped rules apply to (sec-scoped-styles) from the
 * Lean model (`svelte-model css-structure`, formal/lean/SvelteStyle/Pkg17Styling06Command.lean), which runs `prune`,
 * `warnings` and `pageOf`, the definitions that the theorems of formal/lean/SvelteStyle/Pkg17Styling06*.lean are
 * about.
 *
 * Each case is a component with blocks, snippets, components and `{@html ...}` tags, and a style sheet in which `!`
 * stands before every complex selector that is reported with css_unused_selector. The model decides: the script fails
 * if the positions that it reports are not those of the marks. `@` in a style sheet is replaced by a declaration of
 * its own; the test compares, for every element of the page, whether it bears the scope and which declarations
 * apply with those of the model. The markup of the child components is generated from the same description that the
 * model gets.
 *
 *   node tools/lean-packages/17-styling-06.js           write the tests
 *   node tools/lean-packages/17-styling-06.js --check   compare them with the files, write nothing
 *
 * SVELTE_MODEL_BIN names another svelte-model than formal/lean/.lake/build/bin/svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-06');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- templates: source text, `Pkg17Styling06.Node` and `World` --------------------------------------

/**
 * @typedef {{ next: number, snippets: Map<string, number>, pick: any[], count: any[], lays: any[] }} Ctx
 * @typedef {{ html: () => string, json: (c: Ctx) => any, declare?: (c: Ctx) => void, kids?: T[] }} T a node of the template
 * @typedef {{ tag: string, cls: string, kids: Lay[] } | 'kids' | { prop: string }} Lay what another component or the page shows
 */

const VOID = ['link', 'meta'];
const open = (/** @type {string} */ tag, /** @type {string} */ cls) => `<${tag}${cls ? ` class="${cls}"` : ''}>`;
const htmls = (/** @type {T[]} */ kids) => kids.map((k) => k.html()).join('');
const split = (/** @type {string} */ name) => {
	const [tag, ...classes] = name.split('.');
	return { tag, cls: classes.join(' ') };
};
/** An element, `p.a.b` for its name and classes. @param {string} name @param {...T} kids @returns {T} */
const el = (name, ...kids) => {
	const { tag, cls } = split(name);
	const text = tag === 'style' ? 'em { top: 0 }' : 'x';
	return {
		kids,
		html: () => open(tag, cls) + (VOID.includes(tag) ? '' : `${htmls(kids) || text}</${tag}>`),
		json: (c) => ({
			el: {
				id: c.next++,
				tag,
				attrs: cls ? [{ attr: { name: 'class', v: { text: { s: cls } } } }] : [],
				kids: kids.length ? kids.map((k) => k.json(c)) : ['text']
			}
		})
	};
};
/** `{#if yes}...{:else}...{/if}`, of which the first branch is shown. @param {T[]} a @param {T[]} [b] @returns {T} */
const either = (a, b) => ({
	kids: [...a, ...(b ?? [])],
	html: () => `{#if yes}${htmls(a)}${b ? `{:else}${htmls(b)}` : ''}{/if}`,
	json: (c) => {
		const id = c.next++;
		c.pick.push([id, 0]);
		return { cond: { id, frags: [a.map((k) => k.json(c)), b ? b.map((k) => k.json(c)) : null] } };
	}
});
/** `{#each [1, 2] as _}...{/each}`. @param {...T} kids @returns {T} */
const twice = (...kids) => ({
	kids,
	html: () => `{#each [1, 2] as _}${htmls(kids)}{/each}`,
	json: (c) => {
		const id = c.next++;
		c.count.push([id, 2]);
		return { each: { id, body: kids.map((k) => k.json(c)), alt: null } };
	}
});
/** `{#snippet name()}...{/snippet}`. @param {string} name @param {...T} kids @returns {T} */
const snippet = (name, ...kids) => ({
	kids,
	html: () => `{#snippet ${name}()}${htmls(kids)}{/snippet}`,
	declare: (c) => void c.snippets.set(name, c.next++),
	json: (c) => ({ snippet: { id: c.snippets.get(name), name, kids: kids.map((k) => k.json(c)) } })
});
const snip = (/** @type {Ctx} */ c, /** @type {string} */ name) => {
	const id = c.snippets.get(name);
	if (id === undefined) throw new Error(`no snippet ${name}`);
	return id;
};
/** `{@render name()}`. @param {string} name @returns {T} */
const render = (name) => ({
	html: () => `{@render ${name}()}`,
	json: (c) => {
		const id = c.next++;
		c.lays.push([id, [{ snip: { s: snip(c, name) } }]]);
		return { wrap: { id, kind: 'render', kids: [], refs: [{ snip: { id: snip(c, name) } }] } };
	}
});
/** `{@render (yes ? name : null)?.()}`: a callee that the compiler does not resolve. @param {string} name @returns {T} */
const renderUnknown = (name) => ({
	html: () => `{@render (yes ? ${name} : null)?.()}`,
	json: (c) => {
		const id = c.next++;
		c.lays.push([id, [{ snip: { s: snip(c, name) } }]]);
		return { wrap: { id, kind: 'render', kids: [], refs: ['unknown'] } };
	}
});
/** An element that is not one of the component. @param {string} name @param {...Lay} kids @returns {Lay} */
const own = (name, ...kids) => ({ ...split(name), kids });
const prop = (/** @type {string} */ name) => ({ prop: name });
/** @param {Lay[]} lays @param {(name: string) => string} slot @returns {string} */
const layHtml = (lays, slot) =>
	lays.map((l) => (l === 'kids' ? slot('children') : 'prop' in l ? slot(l.prop) : `${open(l.tag, l.cls)}${layHtml(l.kids, slot) || 'x'}</${l.tag}>`)).join('');
/** @param {Lay[]} lays @param {(name: string) => any} slot @returns {any[]} */
const layJson = (lays, slot) =>
	lays.map((l) => (l === 'kids' ? 'kids' : 'prop' in l ? slot(l.prop) : { own: { tag: l.tag, cls: l.cls, kids: layJson(l.kids, slot) } }));
/** `{@html ...}`. @param {...Lay} lays @returns {T} */
const html = (...lays) => ({
	html: () => `{@html ${JSON.stringify(layHtml(lays, () => '')).replaceAll('"', "'").replaceAll("\\'", '"')}}`,
	json: (c) => {
		const id = c.next++;
		c.lays.push([id, layJson(lays, () => null)]);
		return { wrap: { id, kind: 'html', kids: [], refs: [] } };
	}
});
/** `<svelte:head>...</svelte:head>`. @param {...T} kids @returns {T} */
const head = (...kids) => ({
	kids,
	html: () => `<svelte:head>${htmls(kids)}</svelte:head>`,
	json: (c) => ({ head: { kids: kids.map((k) => k.json(c)) } })
});

/** The child components, by name: what each of them shows. @type {Record<string, Lay[]>} */
const CHILDREN = {
	Card: [own('div.card', own('em.title'), 'kids')],
	Bare: ['kids'],
	Lone: [own('em.a', own('p'))],
	Row: [own('ul.list', prop('row')), own('div.rest', 'kids')]
};
/**
 * A component with children; `props` maps its snippet props to snippets of the component.
 * @param {string} name @param {T[]} [kids] @param {Record<string, string>} [props] @returns {T}
 */
const comp = (name, kids = [], props = {}) => ({
	kids,
	html: () => `<${name}${Object.entries(props).map(([k, v]) => ` ${k}={${v}}`).join('')}>${htmls(kids)}</${name}>`,
	json: (c) => {
		const id = c.next++;
		// a prop is a snippet that an attribute names or that is declared in the children
		c.lays.push([id, layJson(CHILDREN[name], (p) => ({ snip: { s: snip(c, props[p] ?? p) } }))]);
		return { wrap: { id, kind: 'comp', kids: kids.map((k) => k.json(c)), refs: Object.values(props).map((v) => ({ snip: { id: snip(c, v) } })) } };
	}
});
const childSource = (/** @type {string} */ name) => {
	const props = new Set(/** @type {string[]} */ ([]));
	const markup = layHtml(CHILDREN[name], (p) => {
		props.add(p);
		return `{@render ${p}?.()}`;
	});
	return `${props.size ? `<script>\n\tlet { ${[...props].join(', ')} } = $props();\n</script>\n\n` : ''}${markup}\n`;
};

// ---- cases -----------------------------------------------------------------------------------------

/** @type {{ name: string, req: string[], what: string, els: T[], css: string, page?: Lay[] }[]} */
const CASES = [
	{
		name: 'child-component',
		req: ['css.analysis.child-component', 'css.scope.only-own-elements'],
		what: 'the elements of a child component are not analyzed: a selector that only they could match is reported and does not apply, and a selector for elements of the component does not apply to them',
		els: [el('div', comp('Card', [el('b')])), comp('Lone'), el('p')],
		css: `
	!em { @ }
	!.card { @ }
	!div > em, p { @ }
	!.a > p { @ }
	div { @ }
	:global(.card) b { @ }
	!:global(.card) > b { @ }
	!:global(em) > b { @ }`
	},
	{
		name: 'child-component-shapes',
		req: ['css.analysis.child-component', 'css.analysis.html-tag'],
		what: 'a selector of any shape that needs an element that only a child component or an {@html ...} tag renders is reported: with nested rules, in a nested rule, and with :is(...), :has(...) and :not(...)',
		els: [el('div', comp('Card', [el('b.a')]), html(own('i', own('b')))), el('p')],
		css: `
	!.card { !& b { @ } !i { @ } @ }
	div { !.title { @ } b { @ } }
	b:is(!.card, .a) { @ }
	!div:has(i) { @ }
	!i b:not(.x) { @ }
	!.title:not(.a) + b { @ }
	div:not(.card) { @ }`
	},
	{
		name: 'html-tag',
		req: ['css.analysis.html-tag', 'css.scope.only-own-elements'],
		what: 'the elements that {@html ...} creates are not analyzed: a selector that only they could match is reported, and no scoped selector applies to them',
		els: [el('div', html(own('em.a', own('i')), own('b.a'))), el('b.a')],
		css: `
	!em { @ }
	!div > i { @ }
	!em + b { @ }
	b { @ }
	.a { @ }
	div :global(.a) { @ }`
	},
	{
		name: 'svelte-head',
		req: ['css.analysis.svelte-head'],
		what: 'the elements inside svelte:head are not matched, and are no siblings or ancestors of the other elements',
		els: [head(el('link.a'), either([el('meta.a')])), el('p.a')],
		css: `
	!link { @ }
	!meta { @ }
	!link ~ p { @ }
	!link + meta { @ }
	.a { @ }
	* { @ }`
	},
	{
		name: 'svelte-head-shapes',
		req: ['css.analysis.svelte-head'],
		what: 'a selector of any shape that needs an element inside svelte:head is reported, and does not apply there: with nested rules, in a nested rule, and with :is(...) and :has(...)',
		els: [head(el('link.a'), el('meta.b')), el('div', el('p.a'))],
		css: `
	!link { !& + meta { @ } !~ p { @ } @ }
	.a { !&:is(link) { @ } !& + .b { @ } @ }
	p:is(!meta, .a) { @ }
	!link:has(+ meta) { @ }
	!div:has(~ link) { @ }`
	},
	{
		name: 'svelte-head-snippet',
		req: ['css.analysis.svelte-head'],
		what: 'an element inside svelte:head is found as a sibling of the elements of a snippet that is rendered next to it, and gets the scope class, but is still not compared with the subject of a selector',
		els: [snippet('s', el('p')), head(el('link'), el('meta'), render('s')), el('p')],
		css: `
	meta + p { @ }
	!meta { @ }
	!link + meta { @ }
	!link + p { @ }
	p { @ }`
	},
	{
		name: 'snippet-unrendered',
		req: ['css.analysis.snippet'],
		what: 'the elements of a snippet that is never rendered are analyzed: selectors that match them are not reported',
		els: [snippet('never', el('i.a', el('u')), el('b')), el('div', snippet('inner', el('s'))), el('p')],
		css: `
	i { @ }
	.a > u { @ }
	i + b { @ }
	s { @ }
	!div s { @ }
	!i + p { @ }`
	},
	{
		name: 'snippet-sites',
		req: ['css.analysis.snippet', 'css.analysis.descendant', 'css.scope.own-elements'],
		what: 'an element of a snippet has the ancestors of every render site, and the rule applies at the sites that match',
		els: [snippet('s', el('i', el('u'))), el('div', render('s')), el('q', el('b', render('s'))), el('p')],
		css: `
	div i { @ }
	div > i { @ }
	q i { @ }
	!q > i { @ }
	b > i > u { @ }
	!p i { @ }
	!i i { @ }`
	},
	{
		name: 'snippet-in-component',
		req: ['css.analysis.snippet', 'css.analysis.descendant', 'css.scope.own-elements'],
		what: 'snippets that a component receives as an attribute or declared in its children, and its other children, have the ancestors of the component, and bear the scope inside its markup',
		els: [
			snippet('item', el('i')),
			el('div', comp('Row', [el('b')], { row: 'item' })),
			el('q', comp('Row', [snippet('row', el('u')), el('s')]))
		],
		css: `
	div i { @ }
	div > b { @ }
	q u { @ }
	q s { @ }
	:global(.list) i { @ }
	:global(.list) u { @ }
	!q i { @ }
	!div u { @ }
	!:global(.list) > i { @ }`
	},
	{
		name: 'snippet-unresolved',
		req: ['css.analysis.descendant', 'css.analysis.sibling'],
		what: 'a render tag with an unresolved callee may render every snippet of the component',
		els: [snippet('s', el('i')), snippet('t', el('u')), el('div', el('b'), renderUnknown('s'))],
		css: `
	div i { @ }
	div > u { @ }
	b + i { @ }
	b ~ u { @ }
	!i + u { @ }
	!i + b { @ }`
	},
	{
		name: 'descendant',
		req: ['css.analysis.descendant'],
		what: 'blocks and components are looked through for the ancestors, the nearest element is the parent',
		els: [el('div', either([comp('Card', [twice(el('p', el('b')))])], [el('q', el('i'))]))],
		css: `
	div > p { @ }
	div b { @ }
	div p > b { @ }
	div > q > i { @ }
	!div > b { @ }
	!div > i { @ }
	!p p { @ }
	!q b { @ }`
	},
	{
		name: 'sibling-blocks',
		req: ['css.analysis.sibling'],
		what: 'an element in an if block may be absent, and one with branches on both sides may not',
		els: [el('div', el('p'), either([el('b')]), el('i')), el('q', el('p'), either([el('u')], [el('s')]), el('kbd'))],
		css: `
	p + b { @ }
	p + i { @ }
	b + i { @ }
	p ~ i { @ }
	s + kbd { @ }
	p ~ kbd { @ }
	!p + kbd { @ }
	!u + s { @ }
	!i ~ b { @ }`
	},
	{
		name: 'sibling-each',
		req: ['css.analysis.sibling', 'css.scope.own-elements'],
		what: 'an element in an each block may be preceded by elements of other iterations',
		els: [el('div', twice(el('b'), el('i'))), el('q', el('p'), twice(either([el('u')])), el('s'))],
		css: `
	i + b { @ }
	b ~ b { @ }
	u + u { @ }
	p + s { @ }
	u + s { @ }
	!b + b { @ }
	!s ~ u { @ }`
	},
	{
		name: 'sibling-components',
		req: ['css.analysis.sibling'],
		what: 'render tags and components may contribute siblings, in place and in their markup, and end no search',
		els: [
			snippet('s', el('i'), el('u')),
			el('div', el('p'), render('s'), el('b')),
			el('q', el('p'), comp('Bare', [el('kbd')]), el('b'))
		],
		css: `
	p + i { @ }
	u + b { @ }
	p + b { @ }
	p + kbd { @ }
	kbd + b { @ }
	i ~ b { @ }
	!i + b { @ }
	!p + u { @ }
	!kbd + p { @ }`
	},
	{
		name: 'sibling-forward',
		req: ['css.analysis.sibling'],
		what: 'the following siblings that an argument of :has(...) asks for are searched in the same way',
		els: [
			snippet('s', el('i'), el('u')),
			el('div', el('p'), render('s'), el('b')),
			el('q', twice(el('kbd'), either([el('s')])))
		],
		css: `
	p:has(+ i) { @ }
	u:has(+ b) { @ }
	p:has(+ b) { @ }
	kbd:has(+ kbd) { @ }
	s:has(~ s) { @ }
	i:has(~ b) { @ }
	!i:has(+ b) { @ }
	!p:has(+ u) { @ }
	!b:has(~ i) { @ }`
	},
	{
		name: 'own-instances',
		req: ['css.scope.own-elements', 'css.scope.only-own-elements', 'css.analysis.child-component'],
		what: 'rules apply to the elements of every instance, in blocks, snippets and the children of other components, and not to the same elements of the parent component around, before and after them',
		els: [
			snippet('s', el('i.a')),
			el('p.a', render('s')),
			comp('Card', [twice(el('b')), render('s')]),
			either([el('u')])
		],
		page: [own('p.a', own('i.a')), own('div', 'kids'), own('b'), own('div.a', own('b'), 'kids', own('u'))],
		css: `
	p { @ }
	i { @ }
	.a { @ }
	p > .a { @ }
	b { @ }
	u { @ }
	b + i { @ }`
	},
	{
		name: 'own-instances-adjacent',
		req: ['css.scope.own-elements', 'css.scope.only-own-elements'],
		what: 'the same elements bear the scope in every instance of the component, also if instances are side by side, and a selector that only elements of two instances could match is still reported',
		els: [el('p.a', el('i')), comp('Card', [el('b')]), twice(el('u'))],
		page: ['kids', 'kids', own('p.a', own('i')), own('div', 'kids', own('u')), 'kids'],
		css: `
	p { @ }
	.a > i { @ }
	b { @ }
	p ~ u { @ }
	u + u { @ }
	!u + p { @ }
	!u ~ .a { @ }`
	},
	{
		name: 'nested-style',
		req: ['css.nested-style.element'],
		what: 'a style element inside the template is an element of the component: selectors match it and it bears the scope',
		els: [el('div', el('style.a'), el('p')), either([el('q', el('style'))])],
		css: `
	style { @ }
	div > style.a { @ }
	style + p { @ }
	!q > .a { @ }
	!style p { @ }`
	},
	{
		name: 'nested-style-shapes',
		req: ['css.nested-style.element'],
		what: 'a style element in a snippet, a block or the children of a component bears the scope if a selector of any shape might apply to it',
		els: [snippet('s', el('style.a')), el('div', render('s'), either([el('style.b')])), comp('Card', [el('style.c'), el('p')])],
		css: `
	div { .a { @ } }
	:is(style, !q).b { @ }
	:global(.card) style:not(.x) { @ }
	!style:has(p) { @ }`
	},
	{
		name: 'nested-style-unmatched',
		req: ['css.nested-style.element'],
		what: 'a style element inside the template that no selector matches does not bear the scope',
		els: [el('div', el('style'), el('p'))],
		css: `
	p { @ }
	!style.a { @ }
	!div style + div { @ }`
	}
];

// ---- the model ------------------------------------------------------------------------------------

/** Properties whose computed value jsdom gives as declared, none of them inherited. @type {[string, string][]} */
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['border-bottom-style', 'dotted'],
	['border-left-style', 'dotted'],
	['float', 'left'],
	['clear', 'both'],
	['position', 'relative'],
	['table-layout', 'fixed'],
	['vertical-align', 'top'],
	['z-index', '3']
];

const cases = CASES.map((c) => {
	let k = 0;
	let css = c.css.replaceAll('@ }', () => {
		if (k >= PROPS.length) throw new Error(`${c.name}: more rules than properties`);
		return `${PROPS[k++].join(': ')}; }`;
	});
	// `.probe` shows which elements bear the scope
	css += '\n\t.probe { outline-style: dotted; }\n';
	const els = [...c.els, el('h1.probe')];
	/** @type {number[]} */
	const marks = [];
	let sheet = '';
	for (const ch of css) {
		if (ch === '!') marks.push(sheet.length);
		else sheet += ch;
	}
	/** @type {Ctx} */
	const ctx = { next: 1, snippets: new Map(), pick: [], count: [], lays: [] };
	const declare = (/** @type {T[]} */ l) => l.forEach((n) => (n.declare?.(ctx), declare(n.kids ?? [])));
	declare(els);
	const template = els.map((e) => e.json(ctx));
	const page = layJson(c.page ?? ['kids'], () => null);
	return { ...c, props: PROPS.slice(0, k), sheet, marks, markup: els.map((e) => e.html()).join('\n'), template, world: { pick: ctx.pick, count: ctx.count, names: [], lays: ctx.lays, page } };
});
/** @type {any[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-structure'], {
		input: JSON.stringify(cases.map((c) => ({ content: c.sheet, template: c.template, world: c.world }))),
		encoding: 'utf8'
	})
);

// ---- the tests ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	const fail = (/** @type {string} */ why) => {
		throw new Error(`${c.name}: ${why}: ${JSON.stringify(r)}`);
	};
	if (r.syntaxError || !r.distinct || r.errors.length) fail('not a style sheet and template of the model');
	if (!r.page) fail('the page is not a possible page');
	if (JSON.stringify(r.warnings) !== JSON.stringify(c.marks)) {
		const at = (/** @type {number[]} */ l) => l.map((i) => JSON.stringify(c.sheet.slice(i, i + 12))).join(' ');
		fail(`the model reports ${at(r.warnings)} and the marks are at ${at(c.marks)}`);
	}
	const children = Object.keys(CHILDREN).filter((n) => c.markup.includes(`<${n}`));
	const script = [
		...children.map((n) => `import ${n} from './${n}.svelte';`),
		...(/\byes\b/.test(c.markup) ? ['const yes = Date.now() > 0;'] : [])
	];
	const source = `${script.length ? `<script>\n${script.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${c.markup}\n\n<style>${c.sheet}</style>\n`;
	if (c.page) {
		files.set(`${c.name}/Styled.svelte`, source);
		files.set(`${c.name}/main.svelte`, `<script>\n\timport Styled from './Styled.svelte';\n</script>\n\n${layHtml(c.page, () => '<Styled />')}\n`);
	} else files.set(`${c.name}/main.svelte`, source);
	for (const n of children) files.set(`${c.name}/${n}.svelte`, childSource(n));
	const names = c.props.map(([p]) => p);
	const only = (/** @type {string[]} */ l) => l.filter((p) => names.includes(p)).sort();
	const inHead = r.elements.filter((/** @type {any} */ e) => e.head);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-06.js from the Lean model of the analyzed template and the
// scoped rules (formal/lean/SvelteStyle/Pkg17Styling06*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element, in document order: its name, whether it bears the scope, and the properties that the rules give it. */
const expected = [
${r.page.map((/** @type {any} */ a) => `\t${JSON.stringify({ tag: a.tag, scoped: a.scoped, props: only(a.props) })}`).join(',\n')}
];
/** Each rule of the style sheet sets one property, in order. */
const PROPS = ${JSON.stringify(Object.fromEntries(c.props))};

export default defineTest({
	spec: ${JSON.stringify([...new Set([...c.req, ...(r.warnings.length ? ['css.unused.warning'] : [])])])},
	description: ${JSON.stringify(`${c.what[0].toUpperCase() + c.what.slice(1)} (client and hydrate only: server rendering has no computed styles)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	warnings: ${JSON.stringify(Array(r.warnings.length).fill('css_unused_selector'))},

	test({ target, assert, window${inHead.length ? ', document' : ''} }) {
		const actual = (el) => {
			const style = window.getComputedStyle(el);
			const props = Object.keys(PROPS).filter((p) => style.getPropertyValue(p) === PROPS[p]).sort();
			el.classList.add('probe');
			return { tag: el.localName, scoped: window.getComputedStyle(el).getPropertyValue('outline-style') === 'dotted', props };
		};
		assert.deepEqual([...target.querySelectorAll('*')].map(actual), expected);${
			inHead.length
				? `
		// the elements inside svelte:head
		assert.deepEqual([...document.head.querySelectorAll('link, meta')].map(actual), [
${inHead.map((/** @type {any} */ e, /** @type {number} */ i) => `\t\t\t${JSON.stringify({ tag: ['link', 'meta'][i], scoped: e.scoped, props: [] })}`).join(',\n')}
		]);`
				: ''
		}
	}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	for (const [name, text] of files) {
		if (!found.includes(name)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(path.join(OUT, name), 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of found) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length} tests`);
}
