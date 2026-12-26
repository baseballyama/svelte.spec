#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-08) for attachment keys, spread
 * attachments and attachments on components (spec/14-element-directives/02-attach-tag.md, sec-attachment-keys)
 * from the Lean model.
 *
 * A test has several cases. A case is a component in runes mode or legacy mode with component tags in an
 * `{#if}` block, optionally in an error boundary; the components have elements, and other component tags, with
 * spread attributes. It is mounted, and then operations assign variables, remove the block, unmount the
 * component, or change the component of a dynamic component tag. What is compared after each step is what
 * `svelte-model component-attachments` computes (formal/lean/SvelteRender/Pkg14ElementDirectives08*.lean:
 * `run`, the function that the theorems are about): the calls of the attachments with their element, the calls
 * of the returned functions with their this value and whether the element is still in the document, the
 * exception that the step throws, the attributes of the elements, and the String keys (`Object.keys`) and
 * Symbol keys of the props that they spread; and at the end the exceptions that the boundary handled.
 *
 * The property of an attach tag on a component may hold the value of the expression or a function (Annex E):
 * the model computes both, and the script fails for a case where they differ. The calls of a step are compared
 * for each element and attachment, since the order between attachments depends on that form.
 *
 *   node tools/lean-packages/14-element-directives-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-14-element-directives-08';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * An expression: its text for the model and for the component, which differ for a function expression.
 * @typedef {string | { model: string, src: string }} Expr
 * An item of a tag: an attribute, a spread of an object, an attach tag (on a component tag), or a spread of
 * the props of the component that contains the tag.
 * @typedef {['attr', string, Expr] | ['obj', Expr] | ['attach', Expr] | ['view']} Item
 * What a component renders: elements (`el`, each with another tag name in a case) and component tags. `view`:
 * the object that its `['view']` items spread, with the names that it leaves out.
 * @typedef {{ el: string, items: Item[] } | { items: Item[], comp: Comp }} Node
 * @typedef {{ view?: ['props' | 'rest' | '$$props' | '$$restProps', string[]], legacy?: boolean, body: Node[] }} Comp
 * `roots`: the component tags of the page. `dynamic`: the page has one, and its name is a variable (`tag`) or
 * it is a `svelte:component`; `swap` in `ops` is the next component. `vars` change, `consts` do not.
 * @typedef {{ title: string, roots: { items: Item[], comp: Comp, swaps?: Comp[] }[], dynamic?: 'tag' | 'svelte:component', vars?: Record<string, string>, consts?: Record<string, string>, ops: Array<'hide' | 'unmount' | 'swap' | Record<string, string>>, legacy?: boolean, boundary?: boolean }} Case
 */
/** @type {Array<{ name: string, spec: string[], description: string, cases: Case[] }>} */
const tests = [];

/** An attachment that returns a function. @param {string} l @param {string} [extra] */
const att = (l, extra = '') => `{fn: '${l}', ret: {fn: 'undo ${l}'}${extra}}`;
/** An attachment that returns nothing. @param {string} l */
const plain = (l) => `{fn: '${l}'}`;
/** An attachment whose returned function throws. @param {string} l */
const bad = (l) => `{fn: '${l}', ret: {fn: 'undo ${l}', throws: 'boom ${l}'}}`;
/** A function expression that is such an attachment, and reads the variable `read`. @param {string} l @param {string} [read] @returns {Expr} */
const inline = (l, read) => ({
	model: att(l, `, fresh: 1${read ? `, reads: ['${read}']` : ''}`),
	src: `(node) => inline('${l}', node${read ? `, ${read}` : ''})`
});
/** An expression with function expressions in it. @param {TemplateStringsArray} s @param {Expr[]} xs @returns {Expr} */
const expr = (s, ...xs) => {
	const text = (/** @type {'model' | 'src'} */ k) => s.map((t, i) => t + (i < xs.length ? (typeof xs[i] === 'string' ? xs[i] : /** @type {any} */ (xs[i])[k]) : '')).join('');
	return { model: text('model'), src: text('src') };
};
/** The case in runes mode and in legacy mode. @param {Case} c @returns {Case[]} */
const modes = (c) => [c, { ...c, title: `${c.title}, in legacy mode`, legacy: true }];
/** The case without and with an error boundary. @param {Case} c @returns {Case[]} */
const bounds = (c) => [c, { ...c, title: `${c.title}, in a boundary`, boundary: true }];

/** @type {Record<string, Comp['view']>} */
const views = { props: ['props', []], rest: ['rest', ['label']], $$props: ['$$props', []], $$restProps: ['$$restProps', ['label']] };
/** A component with one element that spreads its props. @param {string} el @param {string} [view] @returns {Comp} */
const one = (el, view = 'props') => ({ view: views[view], body: [{ el, items: [['view']] }] });
/** A component with elements that spread the object `o`, which it gets as a prop. @param {string[]} els @param {boolean} [legacy] @returns {Case['roots']} */
const spreads = (els, legacy) => [{ items: [['attr', 'o', 'o']], comp: { legacy, body: els.map((el) => ({ el, items: [['obj', 'o']] })) } }];

tests.push({
	name: 'key',
	spec: ['attach.key'],
	description: 'Values under attachment keys of a spread object are applied to each element that spreads it, and are no attributes; falsy values and other Symbols are ignored',
	cases: [
		{
			title: 'an object with several keys',
			roots: [
				{
					items: [['attr', 'o', 'o']],
					comp: {
						body: [
							{ el: 'p', items: [['attr', 'data-a', '1'], ['obj', 'o'], ['attr', 'data-b', '2']] },
							{ el: 'b', items: [['obj', 'o'], ['obj', `u`], ['obj', 'null']] }
						]
					}
				}
			],
			vars: { o: `{'data-a': 'x', '@att0': ${att('a')}, '@sym0': ${plain('no')}, '@att3': ${att('a')}, '@att1': ${plain('b')}, '@att2': null, '@att4': 0, 'data-c': 'y'}` },
			consts: { u: `{'@att1': ${att('c')}, 'data-b': 3}` },
			ops: ['hide']
		},
		{ title: 'in a component in legacy mode', roots: spreads(['p'], true), vars: { o: `{'@att0': ${att('a')}, 'data-c': 'y'}` }, legacy: true, ops: ['unmount'] },
		...['rest', '$$restProps'].map(
			(view) =>
				/** @type {Case} */ ({
					title: `a spread object of a component tag, through ${view}`,
					roots: [{ items: [['obj', 'o'], ['attach', 'f']], comp: { view: views[view], body: [{ el: 'p', items: [['view']] }, { items: [['view'], ['obj', 'null']], comp: one('b', view) }] } }],
					vars: { f: att('f'), o: `{'@att0': ${att('a')}, label: 1, '@sym0': ${plain('no')}, 'data-c': 'y'}` },
					legacy: view === '$$restProps',
					ops: [{ o: `{'@att0': ${att('d')}, 'data-c': 'z'}` }, 'hide']
				})
		),
		...bounds({
			title: 'a value that is not callable',
			roots: spreads(['p']),
			vars: { o: `{'@att1': ${att('a')}, '@att0': 1}` },
			ops: []
		})
	]
});

tests.push({
	name: 'key-update',
	spec: ['attach.key.update', 'attach.key'],
	description: 'When the merged object changes, an equal value under a key is not applied again, another one is applied after the cleanup, and a falsy or missing one is cleaned up',
	cases: [
		...modes({
			title: 'changes of the object',
			roots: spreads(['p', 'b']),
			vars: { o: `{'@att0': ${att('a')}, '@att1': ${att('b')}, 'data-r': 1}` },
			ops: [
				{ o: `{'@att0': ${att('a')}, '@att1': ${att('b')}, 'data-r': 2}` },
				{ o: `{'@att0': ${att('c')}, '@att1': ${att('b')}, 'data-r': 2}` },
				{ o: `{'@att1': ${att('b')}, '@att0': null}` },
				{ o: `{'@att1': ${att('b')}, '@att0': 0}` },
				{ o: `{'@att0': ${att('a')}, '@att1': ${att('b')}}` },
				{ o: `{'@att0': ${att('a')}, 'data-r': 3}` },
				{ o: `{'@att0': ${att('a')}, '@att1': ${att('d')}, '@att2': ${att('e')}}` },
				{ o: 'null' },
				{ o: `{'@att0': ${plain('f')}}` },
				'hide'
			]
		}),
		{
			title: 'a signal that an attachment reads',
			roots: spreads(['p']),
			vars: { n: '1', o: `{'@att0': ${att('a', `, reads: ['n']`)}, '@att1': ${att('b')}}` },
			ops: [{ n: '2' }, { n: '3', o: `{'@att0': ${att('a', `, reads: ['n']`)}, '@att1': ${att('c')}}` }, 'hide']
		},
		...bounds({
			title: 'the returned function throws',
			roots: spreads(['p']),
			vars: { o: `{'@att0': ${bad('a')}, '@att1': ${att('b')}}` },
			ops: [{ o: `{'@att1': ${att('b')}}` }]
		}),
		...bounds({
			title: 'the new value of another key is not callable',
			roots: spreads(['p']),
			vars: { o: `{'@att0': ${att('a')}, '@att1': ${att('b')}, '@att2': ${att('c')}}` },
			ops: [{ o: `{'@att0': ${att('a')}, '@att1': 1, '@att2': ${att('c')}}` }]
		})
	]
});

// The reference compares with the last value that the key had (it keeps one object as `prev`).
tests.push({
	name: 'defect-key-returns',
	spec: ['attach.key.update', 'attach.key'],
	description: 'A value that comes back under a key which the previous merged object did not have is applied again',
	cases: [
		{
			title: 'the property is removed and comes back',
			roots: spreads(['p']),
			vars: { o: `{'@att0': ${att('a')}}` },
			ops: [{ o: '{}' }, { o: `{'@att0': ${att('a')}}` }, 'hide']
		}
	]
});

tests.push({
	name: 'component-prop',
	spec: ['attach.component.prop', 'attach.component.spread'],
	description: 'Each attach tag of a component tag gives the props of each instance its own Symbol key, which stays the same and is not in Object.keys',
	cases: modes({
		title: 'two instances with two attach tags',
		roots: [
			{ items: [['attr', 'data-n', 'n'], ['attach', 'f'], ['attr', 'data-m', '1'], ['attach', 'f']], comp: one('p') },
			{
				items: [['attach', 'f'], ['obj', 'o'], ['attach', inline('i')], ['attr', 'label', 'n']],
				comp: {
					view: views.props,
					body: [
						{ el: 'b', items: [['view']] },
						{ items: [['view'], ['attach', plain('k')]], comp: { view: views.rest, body: [{ el: 'i', items: [['attr', 'data-z', '0'], ['view']] }] } }
					]
				}
			}
		],
		vars: { n: '1', f: att('f'), o: `{'data-n': 5}` },
		ops: [{ n: '2' }, { o: `{'data-k': 6, 'data-n': 7}` }, { f: 'null' }]
	})
});

/** @param {string} view @returns {Comp} */
const outer = (view) => ({
	view: views[view],
	body: [
		{ el: 'p', items: [['attr', 'data-own', '1'], ['view']] },
		{ el: 'b', items: [['view'], ['view']] },
		{ items: [['view']], comp: { view: views[view], body: [{ items: [['view'], ['attach', plain('z')]], comp: one('i', view) }] } }
	]
});
tests.push({
	name: 'component-spread',
	spec: ['attach.component.spread', 'attach.component.prop'],
	description: 'An attach tag on a component is applied to each element that gets the property through the props object, a rest object, $$props or $$restProps',
	cases: [
		...Object.keys(views).map(
			(view, i) =>
				/** @type {Case} */ ({
					title: `through ${view}`,
					roots: [{ items: [['attr', 'label', `'l'`], ['attach', 'a'], ['attach', inline('i')], ['attr', 'data-x', '1'], ['attach', 'n && a'], ['attach', 'null']], comp: outer(view) }],
					vars: { n: '0' },
					consts: { a: att('a') },
					legacy: i > 1,
					ops: [i % 2 ? 'hide' : 'unmount']
				})
		),
		...['1', 'n'].flatMap((v) =>
			bounds({
				title: `the value ${v === 'n' ? 'of a variable ' : ''}is not callable`,
				roots: [{ items: [['attach', 'a'], ['attach', v]], comp: one('p') }],
				vars: { n: '1' },
				consts: { a: att('a') },
				ops: []
			})
		),
		{
			title: 'a member expression',
			roots: [{ items: [['attach', 'o.m'], ['attach', 'c.m']], comp: one('p') }],
			vars: { o: `{m: ${att('m')}}` },
			consts: { c: `{m: ${att('c')}}` },
			ops: ['hide']
		},
		{ title: 'the returned functions throw', roots: [{ items: [['attach', bad('a')], ['attach', 'f']], comp: one('p') }], vars: { f: bad('b') }, ops: ['hide'] },
		// in a boundary, svelte 5.59.2 loses the exception of a second one (sec-annex-f-teardown-throw-in-handling)
		{
			title: 'a returned function throws, in a boundary',
			roots: [{ items: [['attach', bad('a')], ['attach', 'f']], comp: one('p') }],
			vars: { f: att('b') },
			boundary: true,
			ops: ['hide']
		}
	]
});

tests.push({
	name: 'component-dynamic',
	spec: ['attach.component.spread', 'attach.component.prop', 'attach.component.unused'],
	description: 'Each new instance of a dynamic component gets the attachments, and those of the old one are cleaned up',
	cases: /** @type {const} */ (['tag', 'svelte:component']).flatMap((dynamic) =>
		modes({
			title: dynamic,
			dynamic,
			roots: [
				{
					items: [['attr', 'data-n', 'n'], ['attach', 'f'], ['attach', inline('i')]],
					comp: one('p'),
					swaps: [{ view: views.rest, body: [{ el: 'b', items: [['view']] }, { el: 'u', items: [['view']] }] }, { body: [{ el: 'q', items: [] }] }, one('i', '$$props')]
				}
			],
			vars: { n: '1', f: att('f') },
			ops: ['swap', { f: att('g'), n: '2' }, 'swap', { f: att('h') }, 'swap', 'hide']
		})
	)
});

tests.push({
	name: 'component-update',
	spec: ['attach.component.update'],
	description: 'Another value of the attachment expression is applied to the same element after the cleanup of the previous one; a falsy one is only cleaned up',
	cases: modes({
		title: 'other values',
		roots: [
			{
				items: [['attach', 'f'], ['attach', 'n % 2 ? a : b'], ['attach', expr`n % 2 ? ${inline('i')} : ${inline('j')}`], ['attach', 'o.m'], ['attach', 'n > 2 && c']],
				comp: { view: views.props, body: [{ el: 'p', items: [['view']] }, { items: [['view']], comp: one('b', 'rest') }] }
			}
		],
		vars: { f: att('f'), n: '1', o: `{m: ${att('m')}}` },
		consts: { a: att('a'), b: plain('b'), c: att('c') },
		ops: [{ f: att('g') }, { f: 'null' }, { f: `''` }, { f: plain('h') }, { n: '2' }, { n: '3', f: att('f') }, { o: `{m: ${att('l')}}` }, { o: `{m: 0}`, n: '0' }, 'hide']
	})
});

tests.push({
	name: 'component-stable',
	spec: ['attach.component.stable'],
	description: 'Changes of other props than those that the attachment expression reads neither clean the attachment up nor call it again',
	cases: modes({
		title: 'other props change',
		roots: [
			{
				items: [['attr', 'data-n', 'n'], ['attach', inline('i')], ['attach', 'a'], ['attach', 'f'], ['attr', 'label', 'n'], ['attach', expr`m && (${inline('j')})`], ['attach', inline('k', 'm')], ['obj', 'o']],
				comp: { view: views.rest, body: [{ el: 'p', items: [['view']] }, { items: [['attr', 'data-w', '1'], ['view']], comp: one('b', '$$restProps') }] }
			}
		],
		vars: { n: '1', m: '1', f: att('f'), o: `{'data-o': 1}` },
		consts: { a: att('a') },
		ops: [{ n: '2' }, { o: `{'data-o': 2, 'data-q': 3}` }, { n: '3', o: '{}' }, { m: '2' }, { n: '4' }]
	})
});

tests.push({
	name: 'component-unused',
	spec: ['attach.component.unused'],
	description: 'The attachment is not called if the component does not spread the property onto an element',
	cases: modes({
		title: 'components that do not spread the property',
		roots: [
			{ items: [['attach', 'a'], ['attach', 'f'], ['attr', 'data-n', 'n'], ['attr', 'o', 'o']], comp: { body: [{ el: 'p', items: [['obj', 'o'], ['attr', 'data-z', '1']] }] } },
			{
				items: [['attach', 'f']],
				comp: { view: views.props, body: [{ el: 'b', items: [] }, { items: [['view']], comp: { body: [{ el: 'i', items: [['attr', 'data-z', '2']] }] } }] }
			}
		],
		vars: { f: att('f'), n: '1', o: `{'data-o': 1}` },
		consts: { a: att('a') },
		ops: [{ n: '2' }, { f: att('g'), o: `{'data-o': 2}` }, 'hide']
	})
});

// ---- the inputs of the model -------------------------------------------------------------------
/** @param {Expr} e @param {'model' | 'src'} k */
const text = (e, k) => (typeof e === 'string' ? e : e[k]);

/**
 * The template of the model: the component tags, each after the one that contains it, and the elements in tree
 * order. @param {{ items: Item[], comp: Comp }[]} roots
 */
function template(roots) {
	/** @type {any[]} */
	const comps = [];
	/** @type {any[]} */
	const hosts = [];
	/** @type {string[]} */
	const tags = [];
	const items = (/** @type {Item[]} */ xs, /** @type {Comp | null} */ c) =>
		xs.map((x) => {
			if (x[0] === 'view') {
				if (!c?.view) throw new Error('a view needs a component with a view');
				return ['view', ...c.view];
			}
			return x[0] === 'attr' ? ['attr', x[1], text(x[2], 'model')] : [x[0], text(x[1], 'model')];
		});
	const tag = (/** @type {{ items: Item[], comp: Comp }} */ t, /** @type {number | null} */ parent, /** @type {Comp | null} */ c) => {
		const j = comps.push({ parent, items: items(t.items, c) }) - 1;
		for (const n of t.comp.body) {
			if ('el' in n) {
				hosts.push({ owner: j, items: items(n.items, t.comp) });
				tags.push(n.el);
			} else tag(n, j, t.comp);
		}
	};
	for (const r of roots) tag(r, null, null);
	return { tmpl: { comps, hosts }, tags };
}

/** The input of the model for a case, and the tag names of the elements in the order of their numbers. @param {Case} c */
function inputOf(c) {
	const first = template(c.roots);
	const swaps = (c.roots[0].swaps ?? []).map((comp) => template([{ items: c.roots[0].items, comp }]));
	let next = 0;
	const ops = c.ops.map((o) => (o === 'swap' ? { swap: swaps[next++].tmpl } : typeof o === 'string' ? { do: o } : { set: Object.entries(o) }));
	const input = { tmpl: first.tmpl, legacy: c.legacy ?? false, boundary: c.boundary ?? false, vars: Object.entries({ ...c.consts, ...c.vars }), ops };
	return { input, tags: [first, ...swaps].flatMap((t) => t.tags) };
}

// ---- the sources -------------------------------------------------------------------------------
/** The files of a case, by their names. @param {Case} c @param {string} prefix */
function sourcesOf(c, prefix) {
	/** @type {Map<string, string>} */
	const files = new Map();
	let count = 0;
	const names = Object.keys({ ...c.consts, ...c.vars });
	/** The items of a tag as source text. @param {Item[]} xs @param {string} view @param {(e: string) => string} e */
	const items = (xs, view, e) =>
		xs.map((x) => {
			if (x[0] === 'view') return ` {...${view}}`;
			if (x[0] === 'attr') return ` ${x[1]}={${e(text(x[2], 'src'))}}`;
			return x[0] === 'obj' ? ` {...${e(text(x[1], 'src'))}}` : ` {@attach ${e(text(x[1], 'src'))}}`;
		}).join('');
	/** An expression that describes a value. @param {string} s */
	const value = (s) => (s.startsWith('{') ? `build(${s})` : s);
	/** Writes the file of a component. @param {Comp} comp @param {{ items: Item[] }} tag @returns {string} its name */
	const component = (comp, tag) => {
		const name = `${prefix}_${count++}`;
		const [kind, hidden] = comp.view ?? [undefined, []];
		const legacy = comp.legacy || kind === '$$props' || kind === '$$restProps';
		const view = kind === 'rest' ? 'rest' : (kind ?? '');
		/** @type {string[]} */
		const imports = [];
		const body = comp.body.map((n) => {
			if ('el' in n) return `<${n.el}${items(n.items, view, value)}></${n.el}>`;
			const child = component(n.comp, n);
			imports.push(`import ${child} from './${child}.svelte';`);
			return `<${child}${items(n.items, view, value)} />`;
		});
		// the variables of the page that the items read: props with these names, or constants
		const used = names.filter((n) => comp.body.some((b) => b.items.some((x) => x[0] === 'obj' && x[1] === n)));
		const passed = used.filter((n) => tag.items.some((x) => x[0] === 'attr' && x[1] === n));
		const constants = used.filter((n) => !passed.includes(n));
		const declared = [...hidden, ...passed];
		const probes = comp.body.flatMap((n) => ('el' in n ? n.items.filter((x) => x[0] === 'view').map(() => `probe('${n.el}', () => ${view});`) : []));
		const script = [
			...imports,
			`import { build, probe } from './lib.js';`,
			...constants.map((n) => `const ${n} = build(${c.consts?.[n]});`),
			...(kind === 'props'
				? ['let props = $props();']
				: legacy
					? declared.map((n) => `export let ${n} = undefined;`)
					: [`let { ${[...declared, ...(kind === 'rest' ? ['...rest'] : [])].join(', ')} } = $props();`]),
			...probes
		];
		files.set(`${name}.svelte`, `<svelte:options runes={${!legacy}} />\n<script>\n${script.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${body.join('\n')}\n`);
		return name;
	};
	const roots = c.roots.map((r) => [r.comp, ...(r.swaps ?? [])].map((comp) => component(comp, r)));
	const all = roots.flat();
	const state = (/** @type {string} */ v) => (c.legacy ? v : `$state.raw(${v})`);
	const script = [
		...all.map((n) => `import ${n} from './${n}.svelte';`),
		`import { build, handled, inline } from './lib.js';`,
		`const read = { ${Object.keys(c.vars ?? {}).map((n) => `${n}: () => ${n}`).join(', ')} };`,
		...Object.entries(c.consts ?? {}).map(([n, v]) => `const ${n} = build(${v}, read);`),
		...Object.entries(c.vars ?? {}).map(([n, v]) => `let ${n} = ${state(`build(${v}, read)`)};`),
		...(c.dynamic ? [`const components = [${all.join(', ')}];`, `let Current = ${state(all[0])};`] : []),
		`let shown = ${state('true')};`,
		'const ops = [',
		...c.ops.map((o, i) =>
			typeof o === 'string'
				? `\t() => { ${o === 'hide' ? 'shown = false; ' : o === 'swap' ? `Current = components[${c.ops.slice(0, i + 1).filter((x) => x === 'swap').length}]; ` : ''}},`
				: `\t() => { ${Object.entries(o).map(([n, v]) => `${n} = build(${v}, read);`).join(' ')} },`
		),
		'];',
		'export function op(k) {',
		'\tops[k]();',
		'}'
	];
	const tags = c.roots.map((r, i) => {
		const attributes = items(r.items, '', value);
		if (!c.dynamic) return `<${roots[i][0]}${attributes} />`;
		return c.dynamic === 'tag' && !c.legacy ? `<Current${attributes} />` : `<svelte:component this={Current}${attributes} />`;
	});
	const block = `{#if shown}\n\t${tags.join('\n\t')}\n{/if}`;
	const body = c.boundary ? `<svelte:boundary onerror={handled}>\n${block}\n{#snippet failed()}failed{/snippet}\n</svelte:boundary>` : block;
	files.set(`${prefix}.svelte`, `<svelte:options runes={${!c.legacy}} />\n<script>\n${script.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${body}\n`);
	return files;
}

const LIB = `// Generated by tools/lean-packages/14-element-directives-08.js. Do not edit: regenerate.
import { createAttachmentKey } from 'svelte/attachments';

/** The calls since the last step: the element, the attachment, and the call. @type {{ host: string, label: string, text: string }[]} */
let calls = [];
/** The exceptions that the error boundary handled. @type {string[]} */
let errors = [];
/** The values that have been built, by their descriptions. @type {Map<string, any>} */
let values = new Map();
/** The views of props that the elements spread. @type {Map<string, (() => object)[]>} */
let probes = new Map();
/** The Symbols, in the order in which they were found. @type {symbol[]} */
let symbols = [];
/** What \`@att0\` and \`@sym0\` in a description stand for. @type {Record<string, symbol>} */
const keys = {};
for (let i = 0; i < 10; i++) {
	keys[\`@att\${i}\`] = createAttachmentKey();
	keys[\`@sym\${i}\`] = Symbol('other');
}

/** A value as it is shown. @param {any} v @returns {string} */
const show = (v) => (v instanceof Element ? \`<\${v.localName}>\` : typeof v === 'function' ? v.label : String(v));

/** An exception as it is shown. @param {any} e */
export const show_error = (e) => (e instanceof TypeError ? 'TypeError' : e.message);

/** A function that shows its calls. @param {string} fn @param {any} v @param {Record<string, () => unknown>} read @param {Element} [host] */
function create_function(fn, { ret, throws, reads = [] }, read, host) {
	return Object.assign(
		function (/** @type {any[]} */ ...args) {
			const el = host ?? args[0];
			calls.push({
				host: el.localName,
				label: fn.replace('undo ', ''),
				text: \`\${this === undefined ? '' : \`\${show(this)}.\`}\${fn}(\${args.map(show).join(', ')})\${el.isConnected ? '' : ' [out]'}\`
			});
			for (const n of reads) read[n]();
			if (throws !== undefined) throw new Error(throws);
			return ret && create_function(ret.fn, ret, read, el);
		},
		{ label: fn }
	);
}

/**
 * The value that a description describes: \`{fn, ret}\` and \`{fn, throws}\` are functions, which read the
 * variables \`reads\` of the component. Equal descriptions give the same value.
 * @param {any} v @param {Record<string, () => unknown>} [read] @returns {any}
 */
export function build(v, read = {}) {
	if (v === null || typeof v !== 'object') return v;
	const key = JSON.stringify(v);
	if (!values.has(key)) {
		values.set(key, v.fn !== undefined ? create_function(v.fn, v, read) : Object.fromEntries(Object.entries(v).map(([k, x]) => [keys[k] ?? k, build(x, read)])));
	}
	return values.get(key);
}

/** The body of a function expression: \`read\` has been evaluated in it. @param {string} label @param {Element} node @param {unknown} [read] */
export function inline(label, node, read) {
	return create_function(label, { ret: { fn: \`undo \${label}\` } }, {})(node);
}

/** Registers the object that an element spreads. @param {string} el @param {() => object} get */
export function probe(el, get) {
	probes.set(el, [...(probes.get(el) ?? []), get]);
}

/** The \`onerror\` property of the boundary. @param {any} e */
export function handled(e) {
	errors.push(show_error(e));
}

export function reset() {
	[calls, errors, values, probes, symbols] = [[], [], new Map(), new Map(), []];
}

/** The calls, for each element and attachment in their order. */
export function take() {
	const result = calls;
	calls = [];
	return group(result);
}
export const get_errors = () => errors;

/** @param {{ host: string, label: string, text: string }[]} list */
export function group(list) {
	const key = (/** @type {any} */ c) => \`\${c.host} \${c.label}\`;
	return list.toSorted((a, b) => (key(a) < key(b) ? -1 : key(a) > key(b) ? 1 : 0)).map((c) => \`\${c.host}: \${c.text}\`);
}

/** The attributes of the elements, and the keys of the objects that they spread; a Symbol is its number. @param {Element} target */
export function elements(target) {
	return Array.from(target.children, (el) => {
		const attributes = Object.fromEntries(Array.from(el.attributes, (a) => [a.name, a.value]));
		const views = (probes.get(el.localName) ?? []).map((get) => {
			const object = get();
			const numbers = Object.getOwnPropertySymbols(object).map((s) => {
				if (!symbols.includes(s)) symbols.push(s);
				return symbols.indexOf(s);
			});
			return [Object.keys(object), numbers];
		});
		return [el.localName, attributes, views];
	});
}
`;

// ---- the expected values -----------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const all = tests.flatMap((t) => t.cases.map((c, i) => ({ t, c, name: `C${i}`, ...inputOf(c) })));
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['component-attachments'], { input: JSON.stringify(all.map((x) => x.input)), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** What the test shows for one form of the output of the model. @param {any} out @param {string[]} tags */
function expected(out, tags) {
	/** @type {string[]} */
	const symbols = [];
	const steps = out.steps.map((/** @type {any} */ s) => {
		const calls = s.calls.map((/** @type {any} */ e) => {
			const host = tags[e.host];
			const label = /** @type {RegExpMatchArray} */ (e.text.match(/^(?:null\.)?(?:undo )?(\w+)\(/))[1];
			return { key: `${host} ${label}`, text: `${host}: ${e.text.replace(/<(\d+)>/g, (/** @type {string} */ _, /** @type {string} */ n) => `<${tags[Number(n)]}>`)}` };
		});
		const lines = calls.toSorted((/** @type {any} */ a, /** @type {any} */ b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0)).map((/** @type {any} */ e) => e.text);
		const elements = s.hosts.map((/** @type {any} */ h) => [
			tags[h.host],
			Object.fromEntries(h.attributes),
			h.views.map((/** @type {any} */ v) => [
				v.strings,
				v.symbols.map((/** @type {string} */ x) => {
					if (!symbols.includes(x)) symbols.push(x);
					return symbols.indexOf(x);
				})
			])
		]);
		return { lines, throws: s.throws, elements };
	});
	return { steps, handled: out.handled };
}

for (const t of tests) {
	const cases = all.map((x, k) => ({ ...x, out: outs[k] })).filter((x) => x.t === t);
	const results = cases.map(({ c, out, tags }) => {
		if (out.error) throw new Error(`${t.name}, ${c.title}: ${out.error}`);
		const value = expected(out.value, tags);
		if (JSON.stringify(value) !== JSON.stringify(expected(out.function, tags))) {
			throw new Error(`${t.name}, ${c.title}: the result is implementation-defined\n${JSON.stringify(value, null, 1)}\n${JSON.stringify(expected(out.function, tags), null, 1)}`);
		}
		return value;
	});
	const table = cases.map(({ c }, k) => {
		const row = (/** @type {any} */ s, /** @type {number} */ i) => {
			const o = i ? c.ops[i - 1] : 'mount';
			const name = typeof o === 'string' ? o : Object.entries(o).map(([n, v]) => `${n} = ${v}`).join(', ');
			return `\t\t\t[${JSON.stringify(name)}, ${JSON.stringify(s.lines)}, ${JSON.stringify(s.throws)}, ${JSON.stringify(s.elements)}]`;
		};
		return `\t{\n\t\ttitle: ${JSON.stringify(c.title)},\n\t\tsteps: [\n${results[k].steps.map(row).join(',\n')}\n\t\t],\n\t\thandled: ${JSON.stringify(results[k].handled)}\n\t}`;
	});
	for (const x of cases) for (const [f, s] of sourcesOf(x.c, x.name)) files.set(`${t.name}/${f}`, s);
	files.set(`${t.name}/lib.js`, LIB);
	files.set(
		`${t.name}/main.svelte.js`,
		`// Generated by tools/lean-packages/14-element-directives-08.js. Do not edit: regenerate.\n${cases.map((x) => `import ${x.name} from './${x.name}.svelte';`).join('\n')}\n\nexport const components = [${cases.map((x) => x.name).join(', ')}];\nexport { mount, unmount } from 'svelte';\nexport * from './lib.js';\n`
	);
	const throws = results.some((r) => r.steps.some((/** @type {any} */ s) => s.throws !== null));
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/14-element-directives-08.js from the Lean model
// (formal/lean/SvelteRender, Annex D, \`component-attachments\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * For each component: the mount and the operations, each with the calls (\`[out]\`: the element is not in the
 * document), the exception that it throws, and the elements after it, each with its attributes and the String
 * keys and Symbol keys of the props objects that it spreads; and the exceptions that the error boundary handles.
 * @type {Array<{ title: string, steps: Array<[string, string[], string | null, any[]]>, handled: string[] }>}
 */
const cases = [
${table.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',
${throws ? "\tisolate: true, // an exception leaves the flush of svelte 5.59.2, which leaves its batch behind and runs it in later tests\n" : ''}	modes: ['client'],
	async test({ module: m, assert, flushSync }) {
		for (const [i, { title, steps, handled }] of cases.entries()) {
			m.reset();
			const target = document.body.appendChild(document.createElement('section'));
			/** @type {any} */
			let instance;
			for (const [k, [name, lines, error, elements]] of steps.entries()) {
				let thrown = null;
				try {
					if (k === 0) instance = m.mount(m.components[i], { target });
					else if (name === 'unmount') await m.unmount(instance);
					else instance.op(k - 1);
					flushSync();
				} catch (e) {
					thrown = m.show_error(e);
				}
				const step = \`\${title}, step \${k}: \${name}\`;
				assert.deepEqual(m.take(), lines, step);
				assert.equal(thrown, error, \`exception of \${step}\`);
				if (thrown === null) assert.deepEqual(m.elements(target), elements, \`elements after \${step}\`);
			}
			assert.deepEqual(m.get_errors(), handled, \`\${title}, handled by the boundary\`);
			target.remove();
		}
	}
});
`
	);
}

// ---- the files ---------------------------------------------------------------------------------
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${tests.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(`${NAME}: ${tests.length} tests`);
}
