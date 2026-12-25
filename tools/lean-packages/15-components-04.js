#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-04) for the props object of a
 * component element and of `mount` (chapter 15) from the Lean model.
 *
 * The expected values are those that `svelte-model component-props` computes
 * (formal/lean/SvelteReactivity/Pkg15Components04*.lean): what the effects of the child show after the
 * mount and after each change of the parent's state, the console lines (an instance of the child logs
 * "init" when it is created), and the declarations of the wrapper element. Families:
 *
 * - names-*: component.props.names;
 * - values-*: the forms of attribute values (component.props.attribute-value,
 *   component.props.quoted-single-expression);
 * - live-*: attributes that depend on state (component.props.live);
 * - order-*: precedence and `Object.keys` (component.props.order);
 * - spread-*: component.props.spread;
 * - custom-*: component.props.custom-properties;
 * - bind-*: component.bind.export;
 * - mount-*: component.mount.props.
 *
 * The scripts and the model input come from one description of each case. The start tag of the component
 * element is given to the model as the abstract syntax that it constructs from its own parse of the
 * source text (`svelte-model ast`).
 *
 *   node tools/lean-packages/15-components-04.js [--check]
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
const NAME = '90-formal-pkg-15-components-04';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

// ---- values, expressions and operations: the JavaScript text and the model input ---------------
/** @typedef {{ js: string, model: any }} Part */
/** A value: a primitive, undefined, or an object literal. @param {any} v @returns {Part} */
const val = (v) => (v && v.js ? v : v === undefined ? { js: 'undefined', model: { undef: true } } : typeof v === 'object' && v !== null ? { js: JSON.stringify(v), model: { props: Object.entries(v).map(([k, x]) => [k, val(x).model]) } } : { js: JSON.stringify(v), model: v });
/** @param {string | number} k */
const at = (k) => (/^[A-Za-z_$][\w$]*$/.test(String(k)) ? `.${k}` : `[${JSON.stringify(k)}]`);
const op = {
	/** @param {string} x @returns {Part} */
	v: (x) => ({ js: x, model: { var: x } }),
	/** @param {string} x @param {...string} ks @returns {Part} */
	p: (x, ...ks) => ({ js: x + ks.map(at).join(''), model: { path: [x, ...ks] } }),
	/** @param {any} v @returns {Part} */
	c: (v) => ({ js: val(v).js, model: { val: val(v).model } })
};
const act = {
	/** @param {string} x @param {any} v */
	assign: (x, v) => ({ js: `${x} = ${val(v).js};`, model: { assign: [x, val(v).model] } }),
	/** @param {string} x @param {string} k @param {any} v */
	set: (x, k, v) => ({ js: `${x}${at(k)} = ${val(v).js};`, model: { set: [x, [], k, val(v).model] } }),
	/** @param {string} x @param {string} k */
	del: (x, k) => ({ js: `delete ${x}${at(k)};`, model: { del: [x, [], k] } })
};
const read = {
	/** @param {string} k */
	get: (k) => ({ js: `show(props${at(k)})`, model: { get: k } }),
	/** @param {string} k */
	has: (k) => ({ js: `${JSON.stringify(k)} in props`, model: { has: k } }),
	keys: { js: 'JSON.stringify(Object.keys(props))', model: { keys: true } },
	/** @param {string} a @param {string} b */
	same: (a, b) => ({ js: `props${at(a)} === props${at(b)}`, model: { same: [a, b] } })
};
const { get, has, keys, same } = read;
/** An object with accessor properties that log their name, and a data property: an object outside the runtime. */
const ACCESSORS = {
	part: { js: "{ get a() { console.log('get a'); return 1; }, get b() { console.log('get b'); return 2; }, c: 3 }", model: { ext: 1 } },
	objs: [
		{ kind: 'other', proto: null, props: [] },
		{ kind: 'plain', proto: 0, props: [['a', { get: 0, set: null }], ['b', { get: 1, set: null }], ['c', { value: 3 }]] }
	],
	fns: [{ logRet: ['get a', 1] }, { logRet: ['get b', 2] }]
};

/**
 * @typedef {{ js: string, model: any }} Act
 * @typedef {object} Case
 * @property {string} name
 * @property {string[]} spec
 * @property {string} description
 * @property {Array<[string, 'state' | 'raw' | 'plain', any]>} vars
 * @property {string} tag the attributes of the element
 * @property {Part[]} exprs
 * @property {Act[]} reads
 * @property {Array<Act[] | { handler: Act }>} steps
 * @property {any} [mount]
 * @property {string[]} [declared]
 * @property {Part} [parent] an expression that the parent shows
 * @property {string} [exports] exports of the child
 * @property {boolean} [accessors]
 * @property {boolean} [dev]
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} description @param {Partial<Case>} c */
const add = (name, spec, description, c) => cases.push({ name, spec: spec.map((s) => `component.${s}`), description, vars: [], tag: '', exprs: [], reads: [], steps: [], ...c });
const { v, p, c } = op;
const { assign, set, del } = act;

// ---- names -------------------------------------------------------------------------------------
{
	const names = ['class', 'style', 'data-x', 'aria-label', 'onclick', 'ON', 'myProp', 'myprop', 'MYPROP', 'xml:lang', 'a.b', '日本', '-x', '$', 'default', 'constructor'];
	add('names-verbatim', ['props.names', 'props.order'], 'Attributes of a component element with names that have a meaning on an element, that differ in case only, and with punctuation and letters outside ASCII are the props of exactly these names', {
		tag: names.map((n, i) => `${n}="${i}"`).join(' '), reads: [keys, ...names.map(get), get('CLASS'), has('Class')]
	});
	add('names-live', ['props.names', 'props.live'], 'Props named class, style, data-x and onclick follow the state that their attributes read', {
		vars: [['n', 'state', 1]], tag: 'class={n} style="{n}px" data-x="a{n}" onclick={n}', exprs: [v('n')], reads: [keys, ...['class', 'style', 'data-x', 'onclick'].map(get)], steps: [[assign('n', 2)], [assign('n', null)]]
	});
}

// ---- values ------------------------------------------------------------------------------------
add('values-forms', ['props.attribute-value'], 'The value of an attribute without a value, with text, with character references, with an empty text, and with expressions of every type', {
	vars: [['o', 'plain', { x: 1 }]], tag: 'a b="text" c=unquoted d="a &amp; b &lt;" e="" f={0} g={null} h={undefined} i={false} j={o} k="true"', exprs: [c(0), c(null), c(undefined), c(false), v('o')],
	reads: [keys, ...[...'abcdefghijk'].map(get)]
});
add('values-chunks', ['props.attribute-value'], 'The value of an attribute with several chunks is the String that joins them, with nothing for null and undefined', {
	vars: [['n', 'state', 1], ['m', 'state', null]], tag: 'a="{n}{m}" b="x{n}y{m}z" c="{m}{undefined}" d="{false} {0}" e=" {m} "', exprs: [v('n'), v('m'), c(undefined), c(false), c(0)],
	reads: [...'abcde'].map(get), steps: [[assign('n', null), assign('m', 'M')], [assign('n', undefined), assign('m', false)], [assign('n', '')]]
});
add('values-quoted', ['props.quoted-single-expression', 'props.attribute-value'], 'A quoted value of exactly one expression passes the value of the expression, not a String', {
	vars: [['n', 'state', 1], ['o', 'plain', { x: 1 }]], tag: `a="{n}" b='{n}' c={n} d="{o}" e={o} f="{null}" g="{undefined}" h=" {n}"`, exprs: [v('n'), v('o'), c(null), c(undefined)],
	reads: [...[...'abcdefgh'].map(get), same('a', 'c'), same('d', 'e')], steps: [[assign('n', true)], [assign('n', undefined)]]
});

// ---- live --------------------------------------------------------------------------------------
add('live-attribute', ['props.live'], 'Attributes that read state variables, a property of a state proxy and a raw state variable follow every change, and the child is instantiated once', {
	vars: [['n', 'state', 1], ['o', 'state', { k: 1 }], ['r', 'raw', { k: 1 }]], tag: 'a={n} b={o.k} c={r.k} d="{n}-{o.k}" e={n}', exprs: [v('n'), p('o', 'k'), p('r', 'k')],
	reads: [...'abcde'].map(get), steps: [[assign('n', 2)], [set('o', 'k', 2)], [assign('o', { k: 3 })], [assign('r', { k: 4 }), assign('n', 5)], [del('o', 'k')], [set('o', 'k', 6)]]
});
add('live-handler', ['props.live'], 'An event handler of the child reads the current value of a prop', {
	vars: [['n', 'state', 1]], tag: 'a={n}', exprs: [v('n')], steps: [{ handler: get('a') }, [assign('n', 2)], { handler: get('a') }]
});

// ---- order -------------------------------------------------------------------------------------
add('order-precedence', ['props.order'], 'The last attribute or spread attribute that has a name gives its value, and Object.keys lists each name once, at its first occurrence', {
	vars: [['x', 'plain', { b: 'x', a: 'x' }], ['y', 'plain', { c: 'y', b: 'y', d: 'y' }]], tag: 'z="0" a="1" {...x} c="2" {...y} d="3"', exprs: [v('x'), v('y')],
	reads: [keys, ...'zabcd'.split('').map(get)]
});
add('order-nullish', ['props.order', 'props.spread'], 'A property with the value null of a spread object overrides the earlier definitions of its name, and an attribute with the value undefined overrides an earlier spread attribute', {
	vars: [['x', 'plain', { a: null }], ['s', 'state', { a: 1, b: 1 }]], tag: 'a="1" {...s} {...x} b={undefined}', exprs: [v('x'), v('s'), c(undefined)], reads: [keys, get('a'), get('b'), has('b')], steps: [[set('s', 'b', 2), set('s', 'a', undefined)], [set('s', 'c', 3)]]
});
add('order-live', ['props.order', 'props.spread', 'props.live'], 'Which attribute gives a prop is decided at each read: a name that is added to a spread state proxy overrides the earlier attribute, and shows it again when it is removed', {
	vars: [['s', 'state', {}], ['t', 'state', { b: 't' }]], tag: 'a="1" {...s} b="2" {...t} c="3"', exprs: [v('s'), v('t')], reads: [keys, get('a'), get('b'), get('c')],
	steps: [[set('s', 'a', 's')], [set('s', 'b', 's'), set('s', 'c', 's')], [del('t', 'b')], [set('t', 'a', 't')], [del('s', 'a'), del('t', 'a')], [assign('s', null), assign('t', undefined)]]
});

// ---- spread ------------------------------------------------------------------------------------
add('spread-nullish', ['props.spread'], 'A spread attribute whose value is null or undefined contributes nothing', {
	vars: [['s', 'state', null], ['w', 'raw', undefined]], tag: 'a="1" {...null} {...undefined} {...s} {...w}', exprs: [c(null), c(undefined), v('s'), v('w')], reads: [keys, get('a'), get('b')],
	steps: [[assign('s', { b: 1 })], [assign('w', { a: 2 })], [assign('s', undefined), assign('w', null)]]
});
add('spread-proxy', ['props.spread', 'props.live'], 'Properties that are added to, removed from and replaced in a spread state proxy, and the replacement of the object, are reflected in the props', {
	vars: [['s', 'state', { a: 1, b: { x: 1 } }]], tag: '{...s}', exprs: [v('s')], reads: [keys, get('a'), get('b'), get('c'), has('c'), has('a')],
	steps: [[set('s', 'a', 2)], [set('s', 'c', 3)], [del('s', 'a')], [set('s', 'b', null)], [assign('s', { c: 4, a: 5 })], [set('s', 'a', undefined)]]
});
// Only one key at a time is an added key of the state proxy: the order of several is implementation-defined (Annex E).
add('spread-keys', ['props.spread', 'props.order'], 'A child that only lists the keys of its props sees a property that is added to a spread state proxy, or removed from it, although nothing has read this property', {
	vars: [['s', 'state', { b: 1, a: 1 }]], tag: 'x="1" {...s} y="2"', exprs: [v('s')], reads: [keys],
	steps: [[set('s', 'c', 3)], [set('s', 'c', 4)], [del('s', 'b')], [del('s', 'c')], [set('s', 'y', 5)], [set('s', 'b', undefined)]]
});
add('spread-array', ['props.spread'], 'The indices of a spread array state proxy are props: elements that are added, replaced and removed are reflected in the props and in their keys', {
	vars: [['s', 'state', { js: '[1, 2]', model: { lit: [1, 2] } }]], tag: '{...s}', exprs: [v('s')], reads: [keys, get(0), get(2)], steps: [[set('s', 2, 3)], [set('s', 0, 4)], [set('s', 'length', 1)]]
});
add('spread-raw', ['props.spread', 'props.live'], 'The replacement of a raw state variable that is spread is reflected in the props; a mutation of its object is not tracked, and is seen by the next read', {
	vars: [['r', 'raw', { a: 1 }]], tag: '{...r}', exprs: [v('r')], reads: [keys, get('a'), get('b')],
	steps: [[assign('r', { b: 2 })], [set('r', 'a', 3)], { handler: get('a') }, [assign('r', { a: 4 })]]
});
add('spread-plain', ['props.spread'], 'A mutation of a spread object that is not reactive is not tracked; the first read of a prop gets the value that the property has at that read', {
	vars: [['o', 'plain', { a: 1, b: 1 }]], tag: '{...o}', exprs: [v('o')], reads: [keys, get('a')], steps: [[set('o', 'a', 2), set('o', 'b', 2)], { handler: get('b') }, { handler: get('a') }]
});
for (const [key, kind, what] of /** @type {const} */ ([['plain', 'plain', 'a plain object'], ['raw', 'raw', 'the object of a raw state variable']]))
	add(`spread-accessor-${key}`, ['props.spread'], `Creating the props does not read the accessor properties of ${what} that is spread: they are called when the child reads the props`, {
		vars: [['o', kind, ACCESSORS.part]], tag: 'x="1" {...o} b="2"', exprs: [v('o')], accessors: true, reads: [get('c'), get('b'), get('x')], steps: [{ handler: get('b') }, { handler: get('a') }]
	});

// ---- custom properties -------------------------------------------------------------------------
add('custom-not-passed', ['props.custom-properties'], 'Attributes whose names start with -- are no props and set custom properties of the wrapper element; a name with one hyphen is a prop', {
	vars: [['n', 'state', 'red'], ['o', 'plain', { a: 2 }]], tag: '--x="blue" a="1" --y={n} --z={null} --W="{n}-{null}1" -b="3" {...o} --e=""', exprs: [v('n'), c(null), v('o')],
	reads: [keys, get('--x'), get('--y'), get('a'), get('-b'), has('--x')], steps: [[assign('n', 'green')], [assign('n', undefined)], [assign('n', 5)]]
});
add('custom-only', ['props.custom-properties'], 'A component element with custom property attributes only has no props', { tag: '--x="1"', reads: [keys, get('--x')] });
add('custom-spread', ['props.custom-properties', 'props.spread'], 'A property whose name starts with -- of a spread object is a prop: only attributes set custom properties', {
	vars: [['s', 'state', { '--x': 1 }]], tag: '{...s} --y="2"', exprs: [v('s')], reads: [keys, get('--x'), get('--y')], steps: [[set('s', '--y', 3)]]
});

// ---- bind: with the name of an instance export --------------------------------------------------
for (const dev of [false, true])
	add(`bind-export${dev ? '-dev' : ''}`, ['bind.export'], `A bind directive with the name of an instance export that is not a prop of the child is no error and does not assign the binding${dev ? ', in development mode' : ''}`, {
		vars: [['x', 'state', 'parent'], ['f', 'state', undefined], ['n', 'state', 1]], tag: 'bind:value={x} a={n} bind:f', exprs: [v('x'), v('n'), v('f')], declared: ['a'], reads: [get('a')], parent: v('x'),
		exports: "export const value = 'exported';\n\texport function f() {}", steps: [[assign('n', 2)], [assign('x', 'changed')]], dev
	});

add('bind-export-passed', ['bind.export'], 'A bind directive with the name of an instance export passes a prop of this name, which a child that keeps the whole props object sees', {
	vars: [['x', 'state', 'parent']], tag: 'bind:value={x} a="1"', exprs: [v('x')], reads: [keys, get('value')], parent: v('x'), exports: "export const value = 'exported';", steps: [[assign('x', 'changed')]]
});

// ---- mount -------------------------------------------------------------------------------------
add('mount-none', ['mount.props'], 'mount without the props option gives the root instance an empty props object', { mount: {}, reads: [keys, get('a'), has('a')] });
add('mount-plain', ['mount.props'], 'mount passes the object of the props option itself: a later read sees a mutation, which is not tracked', {
	vars: [['o', 'plain', { b: 1, a: null }]], mount: { props: v('o') }, reads: [keys, get('a'), get('b'), get('c')], steps: [[set('o', 'b', 2)], { handler: get('b') }]
});
add('mount-proxy', ['mount.props'], 'When the props option of mount is a state proxy, properties that are replaced, added and removed update the instance, which is not created again', {
	vars: [['s', 'state', { a: 1 }]], mount: { props: v('s') }, reads: [keys, get('a'), get('b'), has('b')], steps: [[set('s', 'a', 2)], [set('s', 'b', 3)], [del('s', 'a')], [set('s', 'a', undefined)]]
});
add('mount-keys', ['mount.props'], 'When the props option of mount is a state proxy, a child that only lists the keys of its props sees a property that is added or removed, although nothing has read this property', {
	vars: [['s', 'state', { a: 1, b: 1 }]], mount: { props: v('s') }, reads: [keys], steps: [[set('s', 'c', 3)], [del('s', 'a')], [del('s', 'c')], [set('s', 'a', 2)]]
});

// ---- the source texts --------------------------------------------------------------------------
const SHOW = "const show = (v) => (v === undefined ? '\"undefined\"' : typeof v === 'object' && v !== null ? '\"[object]\"' : JSON.stringify(v));";
/** @param {Case} k */
const handlers = (k) => k.steps.flatMap((s) => (Array.isArray(s) ? [] : [s.handler]));
/** @param {Case} k */
function child(k) {
	const hs = handlers(k);
	const lines = [k.declared ? `let { ${k.declared.join(', ')} } = $props();` : 'let props = $props();', SHOW, "console.log('init');"];
	if (k.exports) lines.push(k.exports);
	if (hs.length) lines.push(`const reads = [${hs.map((h) => `() => ${h.js}`).join(', ')}];`);
	const js = (/** @type {Act} */ r) => (k.declared ? r.js.replace('props.', '') : r.js);
	return `<script>\n${lines.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${k.reads.map((r) => `<p>{${js(r)}}</p>`).join('\n')}${hs.length ? '\n<button onclick={() => console.log(JSON.parse(reads.shift()()))}>read</button>' : ''}\n`;
}
/** @param {Case} k */
function main(k) {
	const lines = [...(k.mount ? ["import { mount } from 'svelte';"] : []), "import Child from './Child.svelte';"];
	for (const [x, kind, init] of k.vars) lines.push(`${kind === 'plain' ? 'const' : 'let'} ${x} = ${kind === 'plain' ? val(init).js : `${kind === 'raw' ? '$state.raw' : '$state'}(${val(init).js})`};`);
	const steps = k.steps.flatMap((s) => (Array.isArray(s) ? [`() => { ${s.map((a) => a.js).join(' ')} }`] : []));
	if (steps.length) lines.push(`const steps = [\n\t\t${steps.join(',\n\t\t')}\n\t];`);
	const next = steps.length ? '<button onclick={() => steps.shift()()}>next</button>\n' : '';
	const element = k.mount
		? `<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling${k.mount.props ? `, props: ${k.mount.props.js}` : ''} })}>mount</button><div></div>`
		: `<Child${k.tag ? ` ${k.tag}` : ''} />`;
	return `<script>\n${lines.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${next}${k.parent ? `<i>{${k.parent.js}}</i>\n` : ''}${element}\n`;
}

// ---- the model ---------------------------------------------------------------------------------
const sources = cases.map(main);
const converted = sources.map((s) => convert(s, { runes: true }));
const parsed = await runAst(cases.map((_, i) => astItem(sources[i], { fragments: converted[i].syntax.fragments })), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
const inputs = cases.map((k, i) => {
	const a = parsed[i];
	if (!a.ok) throw new Error(`${k.name}: the model rejects the source text: ${JSON.stringify(a.error)}`);
	return {
		...(k.mount ? { mount: k.mount.props ? { props: k.mount.props.model } : {} } : { component: a.component }),
		exprs: k.exprs.map((e) => [e.js, e.model]),
		...(k.accessors ? { objs: ACCESSORS.objs, fns: ACCESSORS.fns } : { objs: [ACCESSORS.objs[0], ACCESSORS.objs[0]] }),
		vars: k.vars.map(([x, kind, init]) => [x, kind, val(init).model]),
		...(k.declared ? { declared: k.declared } : {}),
		reads: [...k.reads.map((r) => r.model), ...(k.parent ? [{ parent: k.parent.model }] : [])],
		steps: k.steps.map((s) => (Array.isArray(s) ? s.map((x) => x.model) : [{ handler: s.handler.model }]))
	};
});
const outs = JSON.parse(execFileSync(BIN, ['component-props'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (outs.error) throw new Error(outs.error);

// ---- the files ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const escape = (/** @type {string} */ s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
cases.forEach((k, i) => {
	/** @type {{ views: any[][], logs: string[][], decls: string[][][] }} */
	const o = outs[i];
	const family = k.name.split('-')[0];
	stats[family] = (stats[family] ?? 0) + 1;
	const texts = (/** @type {any[]} */ view) => view.slice(0, k.reads.length).map((x) => JSON.stringify(x));
	const parents = (/** @type {any[]} */ view) => (k.parent ? [String(view[k.reads.length])] : []);
	const logs = (/** @type {string[]} */ ls) => ls.map((l) => { try { return JSON.parse(l); } catch { return l; } });
	const custom = family === 'custom';
	const decls = (/** @type {string[][]} */ ds) => ['display: contents', ...ds.map(([n, x]) => `${n}: ${x}`)].sort();
	const row = (/** @type {number} */ n) => [...(n === 0 ? [] : [Array.isArray(k.steps[n - 1]) ? 'next' : 'read']), [...parents(o.views[n]), ...texts(o.views[n])], logs(o.logs[n]), ...(custom ? [decls(o.decls[n])] : [])];
	const first = row(0);
	const state = `[...target.querySelectorAll('i, p')].map((e) => e.textContent)`;
	const wrapper = `clientDecls(target.querySelector('svelte-css-wrapper')).sort()`;
	const body = [];
	if (k.mount) body.push(`\t\ttarget.querySelector('button${k.steps.length ? ' + button' : ''}').click();`, '\t\tflushSync();');
	body.push(`\t\tassert.deepEqual(${state}, ${JSON.stringify(first[0])});`, `\t\tassert.deepEqual(logs, ${JSON.stringify(first[1])});`);
	if (custom) body.push(`\t\tassert.deepEqual(${wrapper}, ${JSON.stringify(first[2])});`);
	if (k.steps.length)
		body.push(
			`\t\tfor (const [name, values, lines${custom ? ', decls' : ''}] of [\n${k.steps.map((_, n) => `\t\t\t${JSON.stringify(row(n + 1))}`).join(',\n')}\n\t\t]) {`,
			`\t\t\tlogs.length = 0;\n\t\t\t[...target.querySelectorAll('button')].find((b) => b.textContent === name).click();\n\t\t\tflushSync();\n\t\t\tassert.deepEqual(${state}, values);\n\t\t\tassert.deepEqual(logs, lines);${custom ? `\n\t\t\tassert.deepEqual(${wrapper}, decls);` : ''}\n\t\t}`
		);
	const buttons = [k.steps.some(Array.isArray) ? '<button>next</button>' : '', handlers(k).length ? '<button>read</button>' : ''];
	const html = buttons[0] + parents(o.views[0]).map((x) => `<i>${x}</i>`).join('') + texts(o.views[0]).map((x) => `<p>${escape(x)}</p>`).join('') + buttons[1];
	const flush = k.steps.length || k.mount ? 'flushSync, ' : '';
	files.set(`${k.name}/Child.svelte`, child(k));
	files.set(`${k.name}/main.svelte`, sources[i]);
	files.set(
		`${k.name}/test.js`,
		`// Generated by tools/lean-packages/15-components-04.js from the Lean model\n` +
			`// (formal/lean/SvelteReactivity, Annex D, \`component-props\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n${custom ? `import { clientDecls, serverDecls, stripServer } from '../../17-styling/_lib/wrapper.js';\n` : ''}\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(k.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${k.description} (generated from the Lean model)`)},\n` +
			`\tkind: 'runtime',\n\tcompileOptions: ${JSON.stringify({ runes: true, ...(k.dev ? { dev: true } : {}) })},\n` +
			(k.mount ? `\tmodes: ['client'],\n` : custom ? '' : `\thtml: ${JSON.stringify(html)},\n`) +
			`\n\ttest({ target, assert, ${flush}logs }) {\n${body.join('\n')}\n\t}` +
			(custom ? `,\n\n\ttestServer({ html, assert }) {\n\t\tassert.deepEqual(serverDecls(html).map((d) => d.sort()), ${JSON.stringify([first[2]])});\n\t\tassert.htmlEqual(stripServer(html), ${JSON.stringify(html.replace(/(<button>next<\/button>)?(.*)/, '$1<svelte-css-wrapper>$2</svelte-css-wrapper>'))});\n\t}` : '') +
			`\n});\n`
	);
});

let failed = false;
const old = new Set(fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((d) => d.isFile()).map((d) => path.relative(OUT, path.join(d.parentPath, d.name))) : []);
for (const [f, text] of files) {
	const file = path.join(OUT, f);
	old.delete(f);
	if (check) {
		if (!fs.existsSync(file) || fs.readFileSync(file, 'utf8') !== text) {
			failed = true;
			console.error(`different or missing: ${NAME}/${f}`);
		}
		continue;
	}
	fs.mkdirSync(path.dirname(file), { recursive: true });
	fs.writeFileSync(file, text);
}
for (const f of old) {
	if (check) {
		failed = true;
		console.error(`extra: ${NAME}/${f}`);
	} else {
		fs.unlinkSync(path.join(OUT, f));
		const dir = path.dirname(path.join(OUT, f));
		if (!fs.readdirSync(dir).length) fs.rmdirSync(dir);
	}
}
console.log(`${NAME}: ${cases.length} tests (${Object.entries(stats).map(([k, n]) => `${k} ${n}`).join(', ')})${check ? ' checked' : ''}`);
if (failed) process.exit(1);
