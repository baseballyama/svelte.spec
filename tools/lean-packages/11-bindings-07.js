#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-07) for binding groups whose members come and go, from
 * the Lean model (formal/lean/SvelteRender/Pkg11Bindings07*.lean, `svelte-model bindings-groups`, whose definitions the theorems of
 * the package are about).
 *
 * A case is a template (inputs with `bind:group`, each blocks, if blocks with declaration tags, snippets, child components), the state of
 * the component, and steps: clicks on inputs, given by their number in document order, and statements that change the state. The
 * step `{ now, click }` changes the state and clicks right after the flush, before a microtask runs in the page; it is for removals, whose
 * effect does not wait for one. The model has SameValueZero as its equality, so that NaN is a value with its own identity there and
 * -0 is 0. The generator writes the component, and evaluates the state and the template to tell the model which group bindings the document has
 * after each step: the instance, the scopes and items around each one, its group value and the place that its expression denotes. The
 * groups, the checked properties and the assigned arrays are the model's. `cell()` creates a place: an empty array in the component,
 * a token here.
 *
 * The `defect-*` tests are expected failures of the reference.
 *
 * Usage: node tools/lean-packages/11-bindings-07.js [--check]
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as acorn from 'acorn';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '11-bindings-07';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/* ---------- expressions ---------- */

/** The JSON form of an expression in the model. @param {any} n @returns {any} */
function expr(n) {
	switch (n.type) {
		case 'Identifier':
			return { id: n.name };
		case 'Literal':
			return typeof n.value === 'string' ? { str: n.value } : { lit: String(n.value) };
		case 'ThisExpression':
			return 'this';
		case 'MemberExpression':
			return n.computed ? { idx: [expr(n.object), expr(n.property)] } : { dot: [expr(n.object), n.property.name] };
		case 'BinaryExpression':
			return { op: [expr(n.left), expr(n.right)] };
		case 'ArrayExpression':
			return n.elements.map(expr).reduce((/** @type {any} */ a, /** @type {any} */ b) => ({ op: [a, b] }), { raw: '' });
		case 'TemplateLiteral':
			if (n.expressions.length === 0) return { raw: n.quasis[0].value.cooked };
	}
	throw new Error(`expression ${n.type}`);
}
/** @param {string} source */
const parse = (source) => expr(acorn.parseExpressionAt(source, 0, { ecmaVersion: 'latest' }));
/** @param {string} source @param {any} env */
const evaluate = (source, env) => new Function('$env', `with ($env) { return (${source}); }`)(env);

/** The names of a context pattern: an identifier or `{ a, b }`. @param {string} pattern */
const names = (pattern) => pattern.replace(/[{}\s]/g, '').split(',');

/* ---------- templates ---------- */

/**
 * @typedef {{ group: string, value?: string, radio?: boolean }
 *   | { each: string, as: string, index?: string, key?: string, consts?: Record<string, string>, body: Node[], otherwise?: Node[] }
 *   | { if: string, consts?: Record<string, string>, body: Node[] }
 *   | { snippet: string, param: string, args: string[], body: Node[] }
 *   | { child: string, binds: Record<string, string>, props?: Record<string, string> }} Node
 */

/** @param {Node[]} nodes @returns {string} */
const markup = (nodes) =>
	nodes
		.map((n) => {
			if ('group' in n) return `<input type="${n.radio ? 'radio' : 'checkbox'}" bind:group={${n.group}}${n.value === undefined ? '' : ` value={${n.value}}`} />`;
			if ('each' in n)
				return `{#each ${n.each} as ${n.as}${n.index ? `, ${n.index}` : ''}${n.key ? ` (${n.key})` : ''}}${Object.entries(n.consts ?? {}).map(([k, v]) => `{@const ${k} = ${v}}`).join('')}${markup(n.body)}${n.otherwise ? `{:else}${markup(n.otherwise)}` : ''}{/each}`;
			if ('if' in n)
				return `{#if ${n.if}}${Object.entries(n.consts ?? {}).map(([k, v]) => `{@const ${k} = ${v}}`).join('')}${markup(n.body)}{/if}`;
			if ('snippet' in n) return `{#snippet ${n.snippet}(${n.param})}${markup(n.body)}{/snippet}${n.args.map((a) => `{@render ${n.snippet}(${a})}`).join('')}`;
			return `<${n.child}${Object.entries(n.binds).map(([k, v]) => ` bind:${k}={${v}}`).join('')}${Object.entries(n.props ?? {}).map(([k, v]) => ` ${k}={${v}}`).join('')} />`;
		})
		.join('\n');

/** @param {any} v the JSON form of a value of a test in the model */
const val = (v) => (v !== v ? { obj: 99 } : v === undefined ? { undefined: true } : v !== null && typeof v === 'object' ? { obj: v.id } : v);

/**
 * @param {string} name
 * @param {string[]} spec
 * @param {string} description
 * @param {{ state: Record<string, string>, script?: string, template: Node[], children?: Record<string, Node[]>, read: string,
 *   steps: (number | number[] | string | { now: string, click: number })[] }} c `read` lists the places that are compared; an array of numbers clicks without a flush between
 */
function test(name, spec, description, c) {
	/** @type {any[]} */
	const cells = [];
	const cell = (/** @type {any[]} */ ...items) => {
		const token = { loc: cells.length, items };
		cells.push(token);
		return token;
	};
	const env = Object.assign(new Function(`${c.script ?? ''}\nreturn { ${[...(c.script ?? '').matchAll(/const (\w+)/g)].map((m) => m[1]).join(', ')} };`)(), { cell });
	for (const [k, v] of Object.entries(c.state)) env[k] = evaluate(v, env);

	const numbers = new Map();
	/** @param {any} key a number for each scope, item or instance */
	const number = (key) => {
		if (!numbers.has(key)) numbers.set(key, numbers.size);
		return numbers.get(key);
	};
	/** @type {Map<string, number>} */
	let live = new Map();
	let uids = 0;

	/** The group bindings of the document. */
	function document() {
		/** @type {any[]} */
		const occs = [];
		/** @type {Map<string, number>} */
		const next = new Map();
		/** @param {Node[]} nodes @param {any} env @param {any[]} ctx @param {string} at @param {string} inst */
		const visit = (nodes, env, ctx, at, inst) => {
			nodes.forEach((n, i) => {
				const here = `${at}/${i}`;
				if ('group' in n) {
					const uid = live.get(here) ?? uids++;
					next.set(here, uid);
					const place = evaluate(n.group, env);
					if (!cells.includes(place)) throw new Error(`${name}: ${n.group} is no place`);
					occs.push({ uid, inst: number(`instance ${inst}`), box: !n.radio, expr: parse(n.group), ctx, gv: val(n.value === undefined ? undefined : evaluate(n.value, env)), loc: place.loc });
				} else if ('each' in n) {
					const items = evaluate(n.each, env);
					const declared = [...names(n.as), ...(n.index ? [n.index] : []), ...Object.keys(n.consts ?? {})];
					items.forEach((/** @type {any} */ item, /** @type {number} */ k) => {
						const inner = Object.create(env);
						if (n.as.startsWith('{')) for (const x of names(n.as)) inner[x] = item[x];
						else inner[n.as] = item;
						if (n.index) inner[n.index] = k;
						for (const [x, v] of Object.entries(n.consts ?? {})) inner[x] = evaluate(v, inner);
						const key = n.key ? evaluate(n.key, inner) : k;
						visit(n.body, inner, [{ id: number(n), names: declared, each: parse(n.each), item: number(`item ${n.key ? 'key' : 'index'} ${key}`) }, ...ctx], `${here}[${key}]`, inst);
					});
					if (!items.length && n.otherwise) visit(n.otherwise, env, ctx, `${here}else`, inst);
				} else if ('if' in n) {
					if (!evaluate(n.if, env)) return;
					const inner = Object.create(env);
					for (const [k, v] of Object.entries(n.consts ?? {})) inner[k] = evaluate(v, env);
					visit(n.body, inner, n.consts ? [{ id: number(n), names: Object.keys(n.consts), each: null }, ...ctx] : ctx, here, inst);
				} else if ('snippet' in n) {
					n.args.forEach((a, k) => {
						const inner = Object.create(env);
						inner[n.param] = evaluate(a, env);
						visit(n.body, inner, [{ id: number(n), names: [n.param], each: null }, ...ctx], `${here}(${k})`, inst);
					});
				} else {
					/** @type {any} */
					const props = {};
					for (const [k, v] of Object.entries({ ...n.binds, ...n.props })) props[k] = evaluate(v, env);
					visit(/** @type {any} */ (c.children)[n.child], props, [], here, here);
				}
			});
		};
		visit(c.template, env, [], '', '');
		live = next;
		return occs;
	}

	/** @type {any[]} */
	const steps = [];
	/** @type {{ label: string, code: string, index: number, read: number[] }[]} */
	const points = [];
	/** @type {string[]} */
	const actions = [];
	let known = 0;
	/** @type {any[]} */
	let doc = [];
	const render = () => {
		doc = document();
		for (; known < cells.length; known++) steps.push({ assign: [known, { arr: known + 1, items: cells[known].items.map(val) }] });
		steps.push({ render: doc }, 'flush', 'micro');
	};
	const point = (/** @type {string} */ label, /** @type {string} */ code) =>
		points.push({ label, code, index: steps.length - 1, read: evaluate(c.read, env).map((/** @type {any} */ t) => t.loc) });

	render();
	point('mount', '');
	for (const s of c.steps) {
		if (typeof s === 'string') {
			new Function('$env', `with ($env) { ${s} }`)(env);
			render();
			actions.push(s);
			point(s, `instance.actions[${actions.length - 1}]();`);
		} else if (typeof s === 'object' && 'now' in s) {
			new Function('$env', `with ($env) { ${s.now} }`)(env);
			render();
			actions.push(s.now);
			steps.push({ toggle: doc[s.click].uid }, 'flush');
			point(`${s.now}, then click ${s.click}`, `instance.actions[${actions.length - 1}](); flushSync(); inputs()[${s.click}].click();`);
		} else {
			const clicks = [s].flat();
			for (const n of clicks) {
				if (!doc[n]) throw new Error(`${name}: no input ${n}`);
				steps.push({ toggle: doc[n].uid });
			}
			steps.push('flush');
			point(`click ${clicks.join(' and ')}`, clicks.map((n) => `inputs()[${n}].click();`).join(' '));
		}
	}

	const out = JSON.parse(execFileSync(BIN, ['bindings-groups'], { input: JSON.stringify({ vars: cells.map(() => ({ undefined: true })), steps }), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${name}: ${out.error}`);
	const expected = points.map((p) => {
		const s = out.states[p.index];
		return [s.checked.map((/** @type {boolean} */ b) => (b ? 'x' : '-')).join(''), p.read.map((l) => s.vars[l])];
	});

	const children = Object.entries(c.children ?? {});
	for (const [child, body] of children) {
		const use = JSON.stringify(c.template).includes(`"${child}"`) && find(c.template, child);
		const props = [...Object.keys(use.binds).map((k) => `${k} = $bindable()`), ...Object.keys(use.props ?? {})];
		files.set(`${name}/${child}.svelte`, `<script>\n\tlet { ${props.join(', ')} } = $props();\n</script>\n\n${markup(body)}\n`);
	}
	files.set(
		`${name}/main.svelte`,
		`<script>\n${children.map(([k]) => `\timport ${k} from './${k}.svelte';\n`).join('')}${c.script ? `\t${c.script}\n` : ''}\tconst cell = (...items) => items;\n${Object.entries(c.state)
			.map(([k, v]) => `\tlet ${k} = $state(${v});\n`)
			.join('')}\n\texport const read = () => ${c.read};\n\texport const actions = [\n${actions.map((a) => `\t\t() => { ${a} }`).join(',\n')}\n\t];\n</script>\n\n${markup(c.template)}\n`
	);
	files.set(
		`${name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of binding groups
// (formal/lean/SvelteRender/Pkg11Bindings07*.lean, Annex D, \`bindings-groups\`). Do not edit: regenerate.
import { defineTest } from '#harness';

const show = (v) => (v !== v ? { obj: 99 } : v === 0 ? 0 : v === undefined ? { undefined: true } : v !== null && typeof v === 'object' ? { obj: v.id } : v);

// after the mount and after each step: which inputs are checked, in document order, and the bound arrays
const expected = [
${expected.map((e) => `\t${JSON.stringify(e)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ["client","hydrate"],

	async test({ target, assert, flushSync, tick, instance }) {
		const inputs = () => target.querySelectorAll('input');
		const compare = async (k, label) => {
			flushSync();
			await tick();
			const got = [[...inputs()].map((e) => (e.checked ? 'x' : '-')).join(''), instance.read().map((v) => (Array.isArray(v) ? v.map(show) : show(v)))];
			assert.deepEqual(got, expected[k], \`\${label}: \${JSON.stringify(got)} instead of \${JSON.stringify(expected[k])}\`);
		};
${points.map((p, k) => `${p.code ? `\t\t${p.code}\n` : ''}\t\tawait compare(${k}, ${JSON.stringify(k ? `${k}: ${p.label}` : p.label)});`).join('\n')}
	}
});
`
	);
}
/** The first use of a component. @param {any} nodes @param {string} child @returns {any} */
function find(nodes, child) {
	for (const n of nodes) {
		if (n.child === child) return n;
		const use = find([...(n.body ?? []), ...(n.otherwise ?? [])], child);
		if (use) return use;
	}
}

/* ---------- tests ---------- */

/** @param {string} group @param {string} value @returns {Node} */
const box = (group, value) => ({ group, value });

test('static-groups', ['bind.group.identity'],
	'inputs with one binding expression are in one binding group, wherever they are outside each blocks or in each blocks that the expression does not use; `a.x`, `a["x"]`, `a[k]`, `a[l]` and the same name with another binding are different static groups, although all of them bind one place; the numeric and the String key `1` differ too',
	{
		state: { a: '{ x: cell(), 1: cell() }', k: '"x"', l: '"x"' },
		template: [
			box('a.x', '"0"'), box('a["x"]', '"1"'), box('a[k]', '"2"'), box('a[l]', '"3"'),
			{ if: 'true', body: [box('a.x', '"4"'), box('a[k]', '"5"')] },
			{ if: 'true', consts: { b: 'a' }, body: [box('b.x', '"6"'), box('b.x', '"7"')] },
			{ if: 'true', consts: { b: 'a' }, body: [box('b.x', '"8"')] },
			{ each: '["9"]', as: 'v', body: [box('a.x', 'v')] },
			box('a["x"]', '"10"'), box('a[l]', '"11"'),
			box('a[1]', '"12"'), box('a["1"]', '"13"'), box('a[1]', '"14"')
		],
		read: '[a.x, a[1]]',
		steps: [0, 4, 9, 1, 10, 2, 5, 3, 11, 6, 7, 8, 0, 12, 14, 13, 12]
	});
test('static-snippet', ['bind.group.identity'],
	'the inputs of a snippet that is rendered twice are in one binding group, also when the parameter in the computed key has two values: no each block encloses them',
	{
		state: { a: '{ x: cell(), y: cell() }' },
		template: [{ snippet: 's', param: 'k', args: ['"x"', '"y"'], body: [box('a[k]', '"1"'), box('a[k]', '"2"'), box('a.x', 'k')] }],
		read: '[a.x, a.y]',
		steps: [0, 1, 2, 5, 3, 0]
	});
test('instances', ['bind.group.per-instance', 'bind.group.member-removal'],
	'a component with checkboxes, twice in the page and in an each block, bound to one array: a click assigns the values that are checked in its own instance; the page has its own group with the same value',
	{
		state: { picked: 'cell("a")', list: '["p"]' },
		template: [
			box('picked', '"a"'), box('picked', '"z"'),
			{ child: 'Child', binds: { group: 'picked' }, props: { first: '"a"', second: '"b"' } },
			{ child: 'Child', binds: { group: 'picked' }, props: { first: '"a"', second: '"c"' } },
			{ each: 'list', as: 'v', body: [{ child: 'Child', binds: { group: 'picked' }, props: { first: 'v', second: '"d"' } }] }
		],
		children: { Child: [box('group', 'first'), box('group', 'second'), { each: '["e"]', as: 'x', body: [box('group', 'x')] }] },
		read: '[picked]',
		steps: [1, 3, 4, 6, 2, 9, 'list.unshift("q")', 8, 11, 9, 'list.length = 0', 5, 1]
	});

const options = (/** @type {string} */ group, /** @type {string} */ list = '["a", "b", "c"]') => /** @type {Node} */ ({ each: list, as: 'v', body: [box(group, 'v')] });
test('each-items', ['bind.group.each', 'bind.group.order'],
	'one binding group for each item, by the context, the index, a destructured name, and both contexts of nested each blocks; items are appended and removed at the end',
	{
		state: { items: '[{ sel: cell("b"), o: { sel: cell() } }, { sel: cell(), o: { sel: cell() } }]', a: '[cell(), cell()]' },
		template: [
			{ each: 'items', as: 'x', body: [options('x.sel')] },
			{ each: 'items', as: '_', index: 'i', body: [options('a[i]', '["d", "e"]')] },
			{ each: 'items', as: '{ o }', body: [options('o.sel', '["f", "a"]')] }
		],
		read: '[...items.map((x) => x.sel), ...items.map((x) => x.o.sel), ...a]',
		steps: [0, 3, 2, 6, 8, 7, 10, 11, 12, 1, 'a.push(cell("d")); items.push({ sel: cell("a", "f"), o: { sel: cell("a") } })', 7, 6, 9, 14, 16, 3, 'items.pop()', 4, 0]
	});
test('each-declaration-tag', ['bind.group.each'],
	'one binding group for each item, when the expression references a declaration tag that is a direct child of the body of the each block; a declaration tag in an if block in the body is no declaration of the each block, so that the inputs of all items are in one group',
	{
		state: { items: '[{ sel: cell("b") }, { sel: cell() }]', g: '{ sel: cell() }' },
		template: [
			{ each: 'items', as: 'x', consts: { s: 'x' }, body: [box('s.sel', '"a"'), box('s.sel', '"b"')] },
			{ each: '["c", "d"]', as: 'v', body: [{ if: 'true', consts: { h: 'g' }, body: [box('h.sel', 'v')] }] }
		],
		read: '[...items.map((x) => x.sel), g.sel]',
		steps: [0, 3, 2, 1, 4, 5, 'items.push({ sel: cell("a") })', 5, 2, 4, 0]
	});
test('each-keyed', ['bind.group.each'],
	'one binding group for each item of a keyed each block, by the context and by the index with the index as the key: items are appended, removed at the end and moved, and keep their groups',
	{
		state: { items: '[{ id: 1, sel: cell("b") }, { id: 2, sel: cell() }]', a: '[cell(), cell()]' },
		template: [
			{ each: 'items', as: 'x', key: 'x.id', body: [options('x.sel', '["a", "b"]')] },
			{ each: 'a', as: '_', index: 'i', key: 'i', body: [options('a[i]', '["c", "d"]')] }
		],
		read: '[...items.map((x) => x.sel), ...a]',
		steps: [0, 2, 3, 4, 7, 6, 'items.reverse()', 1, 2, 'items.reverse(); items.push({ id: 3, sel: cell() }); a.push(cell("c"))', 5, 0, 4, 11, 'items.pop(); a.pop()', 3, 4]
	});
test('each-snippet', ['bind.group.each', 'bind.group.identity'],
	'the inputs of a snippet that is declared in an each block belong to the item in which it is declared and are in one group for both renderings; an expression that uses only the parameter of such a snippet does not reference the each block, so that the inputs of all items are in one group',
	{
		state: { items: '[{ sel: cell() }, { sel: cell() }]', g: '{ sel: cell() }' },
		template: [
			{ each: 'items', as: 'x', body: [{ snippet: 's', param: 'v', args: ['"a"', '"b"'], body: [box('x.sel', 'v')] }] },
			{ each: '["c", "d"]', as: 'v', body: [{ snippet: 't', param: 'p', args: ['"sel"'], body: [box('g[p]', 'v')] }] }
		],
		read: '[...items.map((x) => x.sel), g.sel]',
		steps: [0, 3, 1, 2, 4, 5, 0]
	});
test('each-nested', ['bind.group.each'],
	'an each block contributes when the binding expression uses it, and when the collection of a contributing inner block uses it; another enclosing block does not: the inputs of all rows with one column are in one group',
	{
		state: { gs: '[{ sel: cell(), parts: [{ sel: cell() }, { sel: cell() }] }, { sel: cell(), parts: [{ sel: cell() }, { sel: cell() }] }]' },
		template: [
			{ each: 'gs', as: 'g', body: [{ each: 'g.parts', as: 'p', body: [box('p.sel', '"a"'), box('p.sel', '"b"')] }] },
			{ each: '["r", "s"]', as: 'row', body: [{ each: 'gs', as: 'g', body: [box('g.sel', 'row')] }] }
		],
		read: '[...gs.map((g) => g.sel), ...gs.flatMap((g) => g.parts.map((p) => p.sel))]',
		steps: [0, 3, 5, 6, 1, 4, 7, 8, 10, 11, 9, 0, 8, 'gs[0].parts.push({ sel: cell("b") })', 4, 7, 6]
	});
test('each-siblings', ['bind.group.identity', 'bind.group.each'],
	'two each blocks over one array declare different bindings, so that the inputs of an item are in one group for each block; a name that an inner block declares again belongs to the inner block; an outer item with the same number is another item',
	{
		state: { items: '[{ sel: cell(), sub: [{ sel: cell() }] }, { sel: cell(), sub: [{ sel: cell() }] }]' },
		template: [
			{ each: 'items', as: 'x', body: [box('x.sel', '"a"'), box('x.sel', '"b"'), { each: 'x.sub', as: 'x', body: [box('x.sel', '"c"'), box('x.sel', '"d"')] }] },
			{ each: 'items', as: 'x', body: [box('x.sel', '"a"'), box('x.sel', '"e"')] }
		],
		read: '[...items.map((x) => x.sel), ...items.map((x) => x.sub[0].sel)]',
		steps: [0, 1, 9, 8, 4, 2, 7, 6, 3, 10, 5]
	});
test('order', ['bind.group.order', 'bind.group.member-removal'],
	'members that are inserted at the start, in the middle and at the end of the document, one or several in a flush, by if blocks and by a keyed each block, are in document order in the arrays that are assigned after them',
	{
		state: { sel: 'cell("5")', list: '["3", "5"]', first: 'false', middle: 'false', last: 'false' },
		template: [
			{ if: 'first', body: [box('sel', '"1"'), box('sel', '"2"')] },
			{ each: 'list', as: 'v', key: 'v', body: [box('sel', 'v')] },
			{ if: 'middle', body: [box('sel', '"6"')] },
			box('sel', '"7"'),
			{ if: 'last', body: [box('sel', '"8"')] }
		],
		read: '[sel]',
		steps: [2, 'first = true', 1, 0, 'list.splice(1, 0, "4")', 3, 'middle = last = true', 7, 5, 'first = false', 1, 3, 'list.unshift("0"); first = true', 0, 2, 'list.splice(1, 2); middle = false', 1, 'list.splice(1, 0, "x", "y"); middle = true', 4, 6, 3]
	});
test('order-after-moves', ['bind.group.order'],
	'when a keyed each block moves members, a member that is added in the same flush or later puts all members in document order again (the order between the move and the addition is implementation-defined and not tested)',
	{
		state: { sel: 'cell("1", "2", "3", "4")', list: '["1", "2", "3", "4"]', last: 'false' },
		template: [{ each: 'list', as: 'v', key: 'v', body: [box('sel', 'v')] }, { if: 'last', body: [box('sel', '"z"')] }],
		read: '[sel]',
		steps: ['list.reverse()', 'last = true', 4, 0, 0, 'list.reverse(); list.splice(2, 0, "5")', 2, 'list.push(list.shift())', 'list.unshift("6")', 0, 3]
	});
test('duplicates', ['bind.group.no-duplicates', 'bind.group.checkbox', 'bind.group.value-identity'],
	'checked members with the same group value (Strings, numbers, objects, undefined) give one element, at the place of the first; the number 1 and the String "1" differ; when one of them is unchecked its value is left out, although the others were checked, and they get unchecked',
	{
		script: 'const o = { id: 1 }; const p = { id: 2 };',
		state: { sel: 'cell()', show: 'true' },
		template: [
			box('sel', '"a"'), box('sel', '1'), box('sel', 'o'), box('sel', '"b"'), box('sel', '"a"'), box('sel', '"1"'), box('sel', 'p'),
			{ if: 'show', body: [box('sel', 'o'), box('sel', '"b"'), box('sel', '1')] },
			{ group: 'sel' }, { group: 'sel' }
		],
		read: '[sel]',
		steps: [4, 3, 7, 5, 1, 0, 8, [0, 3], 10, 6, 'show = false', 2, 2, 8, [1, 4], 7]
	});
test('duplicates-same-value-zero', ['bind.group.no-duplicates', 'bind.group.checkbox'],
	'group values are the same under SameValueZero: two members with NaN give one element, 0 and -0 give one element, and unchecking one of them leaves the value out; null, undefined, false and the empty String differ',
	{
		state: { sel: 'cell()' },
		template: ['NaN', '0', 'NaN', '-0', 'null', 'undefined', 'false', '""'].map((v) => box('sel', v)),
		read: '[sel]',
		steps: [[0, 2], [1, 3], 4, 5, 6, 7, 2, 1, 3, 0]
	});
test('removal', ['bind.group.member-removal', 'bind.group.no-duplicates'],
	'a member that is removed while it is checked, by an if block, by an each block, or with its component, contributes no more to the arrays that the others assign; the bound array itself changes at the next assignment only, and a member that comes back is checked if the array still has its value',
	{
		state: { sel: 'cell("a", "b", "c", "d")', show: 'true', list: '["c", "d", "e"]' },
		template: [{ if: 'show', body: [box('sel', '"a"')] }, box('sel', '"b"'), { each: 'list', as: 'v', body: [box('sel', 'v')] }, box('sel', '"b"')],
		read: '[sel]',
		steps: ['show = false', 'show = true', 'show = false', 3, 'show = true', 0, 'list.pop()', 'list.push("e")', 'list.pop()', 0, 'show = list.length = 0', 0, 'show = 1; list.push("a", "z")', [0, 3], 'list.length = 1', 1]
	});
test('removal-now', ['bind.group.member-removal'],
	'a checked member that a flush removes contributes no more to the array that a click right after the flush assigns, before any microtask',
	{
		state: { sel: 'cell("a", "b", "c", "d")', show: 'true', list: '["c", "d", "e"]' },
		template: [{ if: 'show', body: [box('sel', '"a"')] }, box('sel', '"b"'), { each: 'list', as: 'v', body: [box('sel', 'v')] }],
		read: '[sel]',
		steps: [{ now: 'show = false', click: 3 }, { now: 'list.splice(1, 2)', click: 0 }, { now: 'list.length = 0', click: 0 }]
	});
test('group-value-changes', ['bind.group.each', 'bind.group.order', 'bind.group.checkbox'],
	'members whose group value changes, because the items of an each block without a key move, stay in their groups and are checked for the new value',
	{
		state: { items: '[{ sel: cell("a"), o: ["a", "b"] }, { sel: cell("b"), o: ["b", "c"] }]' },
		template: [{ each: 'items', as: 'x', body: [{ each: 'x.o', as: 'v', body: [box('x.sel', 'v')] }] }],
		read: '[...items.map((x) => x.sel)]',
		steps: [1, 'items[0].o.unshift("z", "c")', 0, 'items.unshift({ sel: cell("c"), o: ["c"] })', 0, 2, 5, 'items[1].o.shift()', 3, 4]
	});
test('radio', ['bind.group.identity', 'bind.group.member-removal', 'bind.group.radio'],
	'radio buttons in a group: a click assigns the group value, and the other members and the members of other groups follow the bound value, also after a member is removed and added',
	{
		state: { sel: 'cell()', show: 'true' },
		template: [
			{ group: 'sel', value: '"a"', radio: true }, { if: 'show', body: [{ group: 'sel', value: '"b"', radio: true }] },
			{ each: '["b", "c"]', as: 'v', body: [{ group: 'sel', value: 'v', radio: true }] }
		],
		read: '[sel]',
		steps: [0, 1, 'show = false', 2, 0, 1, 'show = true', 3]
	});

test('defect-keyed-items', ['bind.group.each'],
	'keyed each block: after an item is inserted at the start, or removed before another one is appended, each item has its own binding group',
	{
		state: { items: '[{ id: 1, sel: cell() }, { id: 2, sel: cell() }]' },
		template: [{ each: 'items', as: 'x', key: 'x.id', body: [options('x.sel', '["a", "b"]')] }],
		read: '[...items.map((x) => x.sel)]',
		steps: [0, 'items.unshift({ id: 3, sel: cell() })', 1, 0, 5, 'items.splice(0, 1); items.push({ id: 4, sel: cell() })', 4, 1]
	});
test('defect-shadowed-item', ['bind.group.each', 'bind.group.identity'],
	'an each block whose context name is declared again by a declaration tag between it and the input does not contribute: all inputs are bound to one place and are in one binding group',
	{
		state: { g: '{ sel: cell() }' },
		template: [{ each: '["a", "b"]', as: 'x', body: [{ if: 'true', consts: { v: 'x' }, body: [{ if: 'true', consts: { x: 'g' }, body: [box('x.sel', 'v')] }] }] }],
		read: '[g.sel]',
		steps: [0, 1]
	});
test('defect-key-path-strings', ['bind.group.identity'],
	'two literal keys and one literal key that contains the separators of a serialized key path are different key paths, so that the inputs are in different binding groups',
	{
		state: { a: `{ x: { y: cell() }, 'x"].["y': cell() }` },
		template: [box('a["x"]["y"]', '"a"'), box(`a['x"].["y']`, '"b"')],
		read: `[a.x.y, a['x"].["y']]`,
		steps: [0, 1]
	});
test('defect-each-else', ['bind.group.each'],
	'an input in the else branch of an each block belongs to no item of that block: a name of an outer each block that the context of the inner one has too references the outer block',
	{
		state: { gs: '[{ parts: [], sel: cell() }, { parts: [], sel: cell() }]' },
		template: [{ each: 'gs', as: 'x', body: [{ each: 'x.parts', as: 'x', body: [], otherwise: [box('x.sel', '"a"'), box('x.sel', '"b"')] }] }],
		read: '[...gs.map((g) => g.sel)]',
		steps: [0, 3, 1]
	});

/* ---------- write or compare ---------- */

/** @param {string} dir @returns {string[]} */
const listFiles = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((f) => f.isFile()).map((f) => path.relative(dir, path.join(f.parentPath, f.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of listFiles(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
	if (problems.length) {
		console.error(`${path.relative(ROOT, OUT)}:\n  ${problems.join('\n  ')}\nRun: node tools/lean-packages/${KEY}.js`);
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${files.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, file)), { recursive: true });
		fs.writeFileSync(path.join(OUT, file), content);
	}
	console.log(`wrote ${files.size} files to ${path.relative(ROOT, OUT)}`);
}
