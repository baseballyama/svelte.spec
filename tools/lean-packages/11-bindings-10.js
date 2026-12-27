#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-10) for the accessors of bindings: function bindings, member
 * expressions, deriveds and store subscriptions, on elements and on component elements.
 *
 * A case is written once, as a page of the model (the syntax is described in formal/lean/SvelteRender/Pkg11Bindings10Command.lean); this file
 * prints it as Svelte components, and the command `svelte-model pkg-11-bindings-10`, which runs `Page.run`, the function that
 * the theorems are about, gives what every step does. The cases with stores use `svelte-model store-assignments` (`runProg` of
 * SvelteStdlib/Pkg03Scoping06.lean), and the one with keys that a state proxy does not have uses `svelte-model pkg-04-state-08`.
 *
 * How often a flush calls the getter of a two-way function binding is not specified, so the calls of getters in flushes are compared only
 * for read-only bindings, whose getters must not be called at all.
 *
 *   node tools/lean-packages/11-bindings-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-11-bindings-10';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8' }));

// ---- the syntax of the model ----------------------------------------------------------------------

const s = (/** @type {number} */ i) => ({ var: i });
const d = (/** @type {number} */ i) => ({ der: i });
const obj = (/** @type {number} */ n) => ({ obj: n });
/** A member expression with a computed key, or with a name. */
const mem = (/** @type {any} */ o, /** @type {any} */ k) => ({ mem: [o, typeof k === 'string' ? { val: k } : k] });
const get = (/** @type {number} */ i) => ({ get: { s: i } });
const set = (/** @type {number} */ i, /** @type {any} */ e) => ({ set: [i, e] });
const v = (/** @type {number} */ k) => ({ v: k });
const log = (/** @type {string} */ tag, /** @type {any} */ e) => ({ log: [tag, e] });
const code = (/** @type {any[]} */ ...c) => ({ code: c });
const child = (/** @type {number} */ k, /** @type {any} */ e) => ({ child: [k, e] });
const read = (/** @type {number} */ k) => ({ read: k });
const event = (/** @type {number} */ e, /** @type {any} */ x) => ({ event: [e, x] });
const to = (/** @type {any} */ x) => ({ expr: x });
const el = (/** @type {string} */ prop, /** @type {any} */ target) => ({ prop, target, twoWay: prop !== 'naturalWidth', init: prop === 'naturalWidth' ? 0 : prop === 'value' ? '' : false });
const bind = (/** @type {string} */ n, /** @type {any} */ target) => ({ bind: [n, target] });
const prop = (/** @type {string} */ key, /** @type {any} */ more = {}) => ({ key, bindable: true, written: true, ...more });

/**
 * A page of the model with what is only for the test. `texts`: the texts of the parent, with an expression that each shows. `which`: the state variable that
 * holds the component. `form`: how the component element is written. `strict`: the calls of getters are compared for flushes too.
 * @typedef {{ name: string, spec: string[], description: string, vals: any[], ders?: any[][], objs?: any[], script?: any[], els?: any[], texts?: [string, any][],
 *   comp?: any, which?: number, form?: 'svelte:component' | 'svelte:self', strict?: boolean, watch?: any[], ops: any[] }} Case
 */

/** @type {Case[]} */
const cases = [
	{
		name: 'component-variable',
		spec: ['bind.component.get', 'bind.component.set'],
		description: 'a child reads the current value of the bound state variable, and an assignment by the child is seen at once by the parent, by the child and by the other readers after a flush',
		vals: [true],
		els: [el('indeterminate', to(s(0)))],
		texts: [['parent', s(0)]],
		comp: { which: { val: 'A' }, table: { A: [prop('x')] }, items: [bind('x', to(s(0)))] },
		watch: [s(0)],
		ops: [read(0), child(0, false), read(0), 'flush', code(set(0, true)), read(0), 'flush', event(0, false), read(0), 'flush', child(0, false), 'flush']
	},
	{
		name: 'component-member',
		spec: ['bind.component.get', 'bind.component.set', 'bind.runtime.member'],
		description: 'the props bound to o[k] and p[k], for a state proxy and an ordinary object, are read and assigned at the key that k has at that time; without an object the access throws',
		vals: [null, 'a'],
		objs: [{ a: 3, b: 4 }],
		script: [{ obj: { a: 1, b: 2 } }, set(0, v(1))],
		comp: { which: { val: 'A' }, table: { A: [prop('x'), prop('y')] }, items: [bind('x', to(mem(s(0), s(1)))), bind('y', to(mem(obj(0), s(1))))] },
		watch: [mem(s(0), 'a'), mem(s(0), 'b'), mem(obj(0), 'a'), mem(obj(0), 'b')],
		ops: [child(0, 10), child(1, 30), read(0), read(1), 'flush', code(set(1, 'b')), read(0), read(1), child(0, 20), child(1, 40), read(0), read(1), 'flush', code(set(1, 'a')), 'flush', code(set(0, null)), read(0), child(0, 5), code({ obj: { a: 6 } }, set(0, v(1))), read(0), 'flush']
	},
	{
		name: 'component-derived',
		spec: ['bind.accessors.derived', 'bind.component.set'],
		description: 'an assignment to a prop that is bound to a derived overrides the derived until its dependency changes',
		vals: [1, 0],
		ders: [[get(0), { ret: { mul: [v(0), 2] } }]],
		texts: [['parent', d(0)]],
		comp: { which: { val: 'A' }, table: { A: [prop('x')] }, items: [bind('x', to(d(0)))] },
		watch: [d(0), s(0)],
		ops: [child(0, 9), read(0), 'flush', code(set(1, 5)), 'flush', read(0), code(set(0, 3)), read(0), 'flush', child(0, 7), code(set(0, 4)), read(0), 'flush', child(0, 8), 'flush']
	},
	{
		name: 'component-function',
		spec: ['bind.component.function', 'bind.component.get'],
		description: 'a read of a prop with a function binding calls the getter once, and an assignment calls the setter once with the assigned value; the state of the parent changes only as the setters change it',
		vals: [1, 2],
		texts: [['first', s(0)], ['second', s(1)]],
		comp: {
			which: { val: 'A' },
			table: { A: [prop('x'), prop('y')] },
			items: [
				bind('x', { get: [get(0), log('get x', v(0)), { ret: v(0) }], set: [log('set x', v(0)), set(0, { add: [v(0), 100] })] }),
				bind('y', { get: [get(1), log('get y', v(0)), { ret: v(0) }], set: [log('set y', v(0))] })
			]
		},
		watch: [s(0), s(1)],
		ops: [read(0), child(0, 5), read(0), 'flush', child(1, 6), read(1), 'flush', code(set(0, 7), set(1, 8)), read(0), read(1), 'flush']
	},
	{
		name: 'component-not-bindable',
		spec: ['bind.component.get', 'bindable.not-bindable'],
		description: 'a read of a bound prop that the child does not declare with $bindable evaluates the binding expression, or calls the getter once, at the time of the read; an assignment by the child is local until the parent changes the variable, and the getter of a prop that the child assigns is called again only after such a change',
		vals: [1, 2, 3, 7],
		texts: [['parent', s(2)]],
		comp: {
			which: { val: 'A' },
			table: { A: ['x', 'y'].map((key) => prop(key, { bindable: false, written: false })).concat(['z', 'w'].map((key) => prop(key, { bindable: false }))) },
			items: [bind('x', to(s(0))), bind('y', { get: [get(1), log('get y', v(0)), { ret: v(0) }], set: [log('set y', v(0))] }), bind('z', to(s(2))), bind('w', { get: [get(3), log('get w', v(0)), { ret: v(0) }], set: [log('set w', v(0))] })]
		},
		watch: [s(0), s(1), s(2), s(3)],
		ops: [read(0), read(1), read(2), code(set(0, 5)), read(0), code(set(1, 6)), read(1), 'flush', child(2, 9), read(2), 'flush', code(set(2, 4)), read(2), 'flush', read(3), read(3), code(set(3, 8)), read(3), read(3), child(3, 10), read(3), 'flush', code(set(3, 11)), read(3), 'flush']
	},
	{
		name: 'component-precedence',
		spec: ['bind.component.precedence'],
		description: 'a bound prop wins over spread attributes with the same name, before or after the directive, for reads and assignments; the other props of the spread attributes are passed',
		vals: [1, 2, 3],
		comp: {
			which: { val: 'A' },
			table: { A: [prop('x'), prop('y'), prop('z', { bindable: false, written: false })] },
			items: [bind('x', to(s(0))), { spread: [['x', s(2)], ['y', s(2)], ['z', s(2)]] }, bind('y', to(s(1)))]
		},
		watch: [s(0), s(1), s(2)],
		ops: [read(0), read(1), read(2), child(0, 10), child(1, 20), read(0), read(1), 'flush', code(set(2, 30)), read(0), read(1), read(2), 'flush', code(set(0, 11), set(1, 21)), 'flush']
	},
	...['', 'svelte:component'].map(
		(form) =>
			/** @type {Case} */ ({
				name: form ? 'component-dynamic-svelte-component' : 'component-dynamic',
				spec: ['bind.component.dynamic', 'bind.this.component'],
				description: `after a change of the component of ${form ? 'svelte:component' : 'a component element'}, the new instance reads and assigns the same bound state variable, member expression and function binding, and bind:this has the new instance`,
				vals: ['A', 1, null, { undef: true }, 5],
				which: 0,
				form,
				script: [{ obj: { k: 2 } }, set(2, v(0))],
				texts: [['parent', s(1)]],
				comp: {
					which: s(0),
					table: { A: [prop('x'), prop('y')], B: [prop('z'), prop('y'), prop('x')] },
					items: [
						bind('x', to(s(1))),
						bind('y', to(mem(s(2), 'k'))),
						bind('z', { get: [get(4), log('get z', v(0)), { ret: v(0) }], set: [log('set z', v(0)), set(4, v(0))] })
					],
					this: to(s(3))
				},
				watch: [s(1), mem(s(2), 'k'), s(3), s(4)],
				ops: [
					child(0, 10), 'flush', code(set(0, 'B')), 'flush', read(2), read(1), child(2, 11), child(1, 12), child(0, 13), read(2), read(1), read(0), 'flush',
					code(set(1, 14)), read(2), 'flush', code(set(0, { undef: true })), 'flush', code(set(1, 15)), code(set(0, 'A')), 'flush', read(0), child(0, 16), child(1, 17), 'flush'
				]
			})
	),
	{
		name: 'component-self',
		spec: ['bind.component.dynamic', 'bind.component.set', 'bind.this.component'],
		description: 'the bindings of svelte:self apply to the nested instance',
		vals: [1, { undef: true }],
		form: 'svelte:self',
		texts: [['parent', s(0)]],
		comp: { which: { val: 'Self' }, table: { Self: [prop('x')] }, items: [bind('x', to(s(0)))], this: to(s(1)) },
		watch: [s(0), s(1)],
		ops: [read(0), child(0, 2), read(0), 'flush', code(set(0, 3)), read(0), 'flush']
	},
	{
		name: 'element-function',
		spec: ['bind.runtime.function'],
		description: 'an event of an element with a function binding calls the setter once with the new value and assigns nothing else, and the element gets the value of the getter',
		vals: [true, true],
		els: [
			el('indeterminate', { get: [get(0), log('get a', v(0)), { ret: v(0) }], set: [log('set a', v(0)), set(0, v(0))] }),
			el('indeterminate', { get: [get(1), log('get b', v(0)), { ret: v(0) }], set: [log('set b', v(0))] })
		],
		texts: [['a', s(0)], ['b', s(1)]],
		watch: [s(0), s(1)],
		ops: [event(0, false), 'flush', event(1, false), 'flush', code(set(0, true)), 'flush', code(set(1, false)), 'flush', code(set(1, true)), 'flush']
	},
	{
		name: 'element-function-value',
		spec: ['bind.runtime.function'],
		description: 'with bind:value={get, set}, an event calls the setter once with the text and assigns nothing else, and the element gets the value of the getter',
		vals: ['a', 'b'],
		els: [
			el('value', { get: [get(0), log('get a', v(0)), { ret: v(0) }], set: [log('set a', v(0)), set(0, v(0))] }),
			el('value', { get: [get(1), log('get b', v(0)), { ret: v(0) }], set: [log('set b', v(0))] })
		],
		texts: [['a', s(0)], ['b', s(1)]],
		watch: [s(0), s(1)],
		ops: [event(0, 'c'), 'flush', event(1, 'd'), 'flush', code(set(0, 'e')), 'flush', code(set(1, 'f')), 'flush']
	},
	{
		name: 'element-function-readonly',
		spec: ['bind.runtime.function-readonly', 'bind.runtime.function'],
		description: 'the getter of a function binding of a read-only property is never called, and may be null; the setter is called at the setup and after each event',
		vals: [-1, 7],
		strict: true,
		els: [
			el('naturalWidth', { get: null, set: [log('set a', v(0)), set(0, v(0))] }),
			el('naturalWidth', { get: [get(1), log('get b', v(0)), { throw: 'called' }], set: [log('set b', v(0))] })
		],
		texts: [['a', s(0)]],
		watch: [s(0), s(1)],
		ops: [event(0, 100), 'flush', event(1, 200), 'flush', code(set(0, 5), set(1, 6)), 'flush', event(0, 300), 'flush']
	},
	{
		name: 'element-member',
		spec: ['bind.runtime.member'],
		description: 'an event assigns the property of o[k] and of p[k] for the key that k has when the event is dispatched, and the elements show the property of the current key',
		vals: [null, 'a'],
		objs: [{ a: true, b: true }],
		script: [{ obj: { a: true, b: true } }, set(0, v(1))],
		els: [el('indeterminate', to(mem(s(0), s(1)))), el('indeterminate', to(mem(obj(0), s(1))))],
		watch: [mem(s(0), 'a'), mem(s(0), 'b'), mem(obj(0), 'a'), mem(obj(0), 'b')],
		ops: [event(0, false), event(1, false), 'flush', code(set(1, 'b')), 'flush', event(0, false), event(1, false), 'flush', code(set(1, 'a')), event(0, true), event(1, true), 'flush', code(set(1, 'b')), 'flush']
	},
	{
		name: 'element-derived',
		spec: ['bind.accessors.derived'],
		description: 'an event of an element that is bound to a derived overrides the derived until its dependency changes, then the element shows the new result',
		vals: [1, 0],
		ders: [[get(0), { ret: { gt: [v(0), 3] } }]],
		els: [el('indeterminate', to(d(0)))],
		texts: [['parent', d(0)]],
		watch: [d(0)],
		ops: [event(0, true), 'flush', code(set(1, 9)), 'flush', code(set(0, 2)), 'flush', code(set(0, 5)), 'flush', event(0, false), 'flush', code(set(0, 6)), 'flush']
	}
];

// ---- printing -------------------------------------------------------------------------------------

/** @param {any} e @param {string[]} env the names of the values of the function */
function value(e, env = []) {
	if (e === null || e.undef) return 'undefined';
	if (typeof e === 'string') return `'${e}'`;
	if (typeof e !== 'object') return String(e);
	if ('v' in e) return env[e.v];
	const [op, [a, b]] = /** @type {[string, any[]]} */ (Object.entries(e)[0]);
	return `${value(a, env)} ${/** @type {any} */ ({ add: '+', mul: '*', gt: '>' })[op]} ${value(b, env)}`;
}

const literal = (/** @type {any} */ o, /** @type {string[]} */ env = []) => `{ ${Object.entries(o).map(([k, e]) => `${k}: ${value(e, env)}`).join(', ')} }`;

/** @param {Case} c */
function printer(c) {
	const state = (/** @type {number} */ i) => (i === c.which ? 'Comp' : `s${i}`);
	const signal = (/** @type {any} */ x) => ('s' in x ? state(x.s) : `d${x.d}`);
	/** @param {any} x @returns {string} */
	const expr = (x) => {
		if ('var' in x) return state(x.var);
		if ('der' in x) return `d${x.der}`;
		if ('obj' in x) return `p${x.obj}`;
		if ('val' in x) return value(x.val);
		const [o, k] = x.mem;
		return 'val' in k ? `${expr(o)}.${k.val}` : `${expr(o)}[${expr(k)}]`;
	};
	const objects = (c.objs ?? []).map((_, i) => `p${i}`);
	/** @param {any[]} list @param {string[]} params @returns {string} */
	const body = (list, params = []) => {
		const env = [...objects, ...params];
		return list
			.map((st) => {
				const [kind, a] = Object.entries(st)[0];
				if (kind === 'ret') return `return ${value(a, env)};`;
				if (kind === 'throw') return `throw ${value(a, env)};`;
				if (kind === 'log') return `log('${a[0]}', ${value(a[1], env)});`;
				const name = `v${env.length}`;
				if (kind === 'set') {
					env.push(name);
					return `${state(a[0])} = ${a[0] === c.which && typeof a[1] === 'string' ? a[1] : value(a[1], env)};`;
				}
				const right = kind === 'get' ? signal(a) : kind === 'obj' ? literal(a, env) : undefined;
				if (!right) throw new Error(`no source for ${kind}`);
				env.push(name);
				return `const ${name} = ${right};`;
			})
			.join(' ');
	};
	const target = (/** @type {any} */ t) =>
		'expr' in t ? `{${expr(t.expr)}}` : `{${t.get ? `() => { ${body(t.get)} }` : 'null'}, (v) => { ${body(t.set, ['v'])} }}`;
	return { state, expr, body, target };
}

/** The block makes an effect of its own for the text, as in the model: a compiler may use one effect for several texts. */
const bold = (/** @type {string} */ key, /** @type {string} */ e) => `<b data-text="${key}">{#if true}{${e}}{/if}</b>`;
const pattern = (/** @type {any[]} */ props) => props.map((p) => (p.bindable ? `${p.key} = $bindable()` : p.key)).join(', ');
const registration = (/** @type {string} */ name, /** @type {any[]} */ props) =>
	`Object.assign(child, { name: '${name}', id, props: [${props.map((p) => `{ get: () => ${p.key}${p.written ? `, set: (v) => (${p.key} = v)` : ''} }`).join(', ')}] });`;

/** @param {Case} c */
function components(c) {
	const { state, expr, body, target } = printer(c);
	const self = c.form === 'svelte:self';
	const table = c.comp ? Object.entries(c.comp.table) : [];
	/** @type {string[]} */
	const script = [
		`import { page, ${c.comp ? 'child, ' : ''}log } from './page.js';`,
		...(self ? ["import { onDestroy } from 'svelte';"] : table.map(([n]) => `import ${n} from './${n}.svelte';`)),
		...(self ? ['', `let { inner = false, ${pattern(c.comp.table.Self)} } = $props();`, 'export const id = {};'] : []),
		''
	];
	if (!JSON.stringify(c).includes('"log"')) script[0] = script[0].replace(', log', '');
	(c.objs ?? []).forEach((o, i) => script.push(`const p${i} = ${literal(o)};`));
	c.vals.forEach((e, i) => script.push(`let ${state(i)} = $state(${e === null || e.undef ? '' : i === c.which ? e : value(e)});`));
	(c.ders ?? []).forEach((f, i) => script.push(`let d${i} = $derived.by(() => { ${body(f)} });`));
	if (c.script) script.push(`{ ${body(c.script)} }`);
	const codes = c.ops.filter((o) => o.code);
	const register = `Object.assign(page, {
	watch: [${(c.watch ?? []).map((x) => `() => ${expr(x)}`).join(', ')}],
	run: [${codes.map((o) => `\n\t\t() => { ${body(o.code)} }`).join(',')}${codes.length ? '\n\t' : ''}]
});`;
	script.push(`export const used = { page${c.comp ? ', child' : ''} };`, '');
	if (self) script.push(`if (inner) {\n\t${registration('Self', c.comp.table.Self)}\n\tonDestroy(() => child.id === id && (child.name = null));\n} else {\n${register.replace(/^/gm, '\t')}\n}`);
	else script.push(register);
	/** @type {string[]} */
	const markup = [];
	for (const e of c.els ?? []) {
		if (e.prop === 'value') markup.push(`<input data-el bind:value=${target(e.target)} />`);
		else markup.push(e.prop === 'naturalWidth' ? `<img alt="" data-el bind:naturalWidth=${target(e.target)} />` : `<input type="checkbox" data-el bind:${e.prop}=${target(e.target)} />`);
	}
	for (const [key, x] of c.texts ?? []) markup.push(bold(key, expr(x)));
	if (c.comp) {
		const which = 'val' in c.comp.which ? c.comp.which.val : expr(c.comp.which);
		const items = c.comp.items.map((/** @type {any} */ i) =>
			i.bind ? `bind:${i.bind[0]}=${target(i.bind[1])}` : i.attr ? `${i.attr[0]}={${value(i.attr[1])}}` : `{...{ ${i.spread.map((/** @type {any[]} */ [k, x]) => `${k}: ${expr(x)}`).join(', ')} }}`
		);
		if (c.comp.this) items.push(`bind:this=${target(c.comp.this)}`);
		const open = c.form === 'svelte:component' ? `svelte:component this={${which}}` : self ? 'svelte:self inner' : which;
		markup.push(`<${open}${items.map((/** @type {string} */ i) => `\n\t${i}`).join('')}\n/>`);
	}
	const page = self ? `{#if inner}\n${c.comp.table.Self.map((/** @type {any} */ p) => `\t${bold(p.key, p.key)}`).join('\n')}\n{:else}\n${markup.join('\n').replace(/^/gm, '\t')}\n{/if}` : markup.join('\n');
	const tab = (/** @type {string} */ t) => t.replace(/^(?=.)/gm, '\t');
	/** @type {Record<string, string>} */
	const files = { 'main.svelte': `<script>\n${tab(script.join('\n'))}\n</script>\n\n${page}\n` };
	if (!self) {
		for (const [name, props] of table) {
			files[`${name}.svelte`] = `<script>
	import { onDestroy } from 'svelte';
	import { child } from './page.js';

	let { ${pattern(props)} } = $props();
	export const id = {};
	${registration(name, props)}
	onDestroy(() => child.id === id && (child.name = null));
</script>

${props.map((/** @type {any} */ p) => bold(p.key, p.key)).join('\n')}
`;
		}
	}
	files['page.js'] = `/** The code of the page, and the expressions that the test looks at. */
export const page = {};
/** The instance of the child component that was created last, if it exists. */
export const child = { name: null };

/** Records a call of a getter or a setter. */
export const log = (name, v) => console.log([name, v]);
`;
	return files;
}

// ---- tests ----------------------------------------------------------------------------------------

/** A list with one element for each line. */
const rows = (/** @type {any[]} */ l) => `[\n${l.map((x) => `\t${JSON.stringify(x)}`).join(',\n')}\n]`;

/** @param {Case} c */
function pageTest(c) {
	const effs = (c.texts ?? []).map(([key, x]) => {
		const n = (c.objs ?? []).length;
		return 'mem' in x ? null : [{ get: 'var' in x ? { s: x.var } : { d: x.der } }, { view: [key, v(n)] }];
	});
	const out = model('pkg-11-bindings-10', { vals: c.vals.map((x) => x), ders: c.ders, objs: c.objs, script: c.script, els: c.els, effs, comp: c.comp ?? null, watch: c.watch, ops: c.ops });
	let run = 0;
	const kinds = ['flush', ...c.ops];
	const steps = out.steps.map((/** @type {any} */ o, /** @type {number} */ i) => {
		const op = kinds[i];
		const flush = op === 'flush';
		const logs = i === 0 ? [...out.start.log, ...o.log] : o.log;
		if (o.res.throw && !op.child && !('read' in op)) throw new Error(`${c.name}: step ${i} throws`);
		return [
			i === 0 ? 'mount' : flush ? 'flush' : op.code ? { run: run++ } : op,
			{
				...(op.child || op.read !== undefined ? { result: o.res } : {}),
				calls: flush && !c.strict ? logs.filter((/** @type {any[]} */ l) => !l[0].startsWith('get ')) : logs,
				els: o.els,
				texts: Object.fromEntries(Object.entries(o.view).map(([k, x]) => [k.replace('child:', ''), x === null ? '' : String(x)]).sort(([a], [b]) => (a < b ? -1 : 1))),
				watch: o.watch,
				...(c.comp ? { component: o.comp } : {})
			}
		];
	});
	return `// Generated by tools/lean-packages/11-bindings-10.js from the Lean model of the accessors of bindings
// (formal/lean/SvelteRender/Pkg11Bindings10*.lean, Annex D, \`pkg-11-bindings-10\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/** Each step, and what is seen after it: the calls of getters${c.strict ? '' : ' (outside flushes)'} and setters, the properties of the elements, the texts, and the values of the bound expressions. */
const steps = ${rows(steps)};

/** A value in the form of the expected results; child is the current instance. */
function show(v, child) {
	if (v === undefined) return null;
	if (v === null) return 'null';
	return typeof v === 'object' && 'id' in v ? { instance: v.id === child.id ? 'current' : 'old' } : v;
}

function result(f, child) {
	try {
		return { ok: show(f(), child) };
	} catch (e) {
		return { throw: e instanceof TypeError ? 'Error' : e };
	}
}

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model of the accessors of bindings)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ instance, target, assert, logs, flushSync, window }) {
		const { page, child = {} } = instance.used;
		steps.forEach(([step, expected], i) => {
			const got = {};
			if (step === 'flush') flushSync();
			else if (step.run !== undefined) page.run[step.run]();
			else if (step.child) got.result = result(() => child.props[step.child[0]].set(step.child[1]), child);
			else if (step.read !== undefined) got.result = result(child.props[step.read].get, child);
			else if (step.event) {
				const el = target.querySelectorAll('[data-el]')[step.event[0]];
				if (el.localName === 'img') Object.defineProperty(el, 'naturalWidth', { value: step.event[1], configurable: true });
				else el[el.type === 'text' ? 'value' : 'indeterminate'] = step.event[1];
				el.dispatchEvent(new window.Event(el.localName === 'img' ? 'load' : el.type === 'text' ? 'input' : 'change'));
			}
			got.calls = logs.splice(0)${c.strict ? '' : ".filter(([name]) => (step !== 'flush' && step !== 'mount') || !name.startsWith('get '))"}.map(([name, v]) => [name, show(v, child)]);
			got.els = [...target.querySelectorAll('[data-el]')].map((el) => (el.localName === 'img' ? el.naturalWidth : el.type === 'text' ? el.value : el.indeterminate));
			got.texts = Object.fromEntries([...target.querySelectorAll('[data-text]')].map((el) => [el.dataset.text, el.textContent]));
			got.watch = page.watch.map((f) => result(f, child));
			logs.length = 0;
			if ('component' in expected) got.component = child.name;
			assert.deepEqual(got, expected, \`step \${i} (\${JSON.stringify(step)})\`);
		});
	}
});
`;
}

// ---- stores ---------------------------------------------------------------------------------------

/** The bound expressions: `$a`, `$b.x`, `$b.y.z` and `$b[key]`; the values that are assigned, and whether the store is set by the parent. */
const places = [
	{ sub: 0, path: [] },
	{ sub: 1, path: ['x'] },
	{ sub: 1, path: ['y', 'z'] },
	{ sub: 1, path: ['x'], key: true }
];
const place = (/** @type {any} */ p) => p.key ? '$b[page.key]' : ['$a', '$b'][p.sub] + p.path.map((/** @type {string} */ k) => `.${k}`).join('');

function storeTest(/** @type {boolean} */ component) {
	const getter = (/** @type {any} */ p) => p.path.reduce((/** @type {any} */ e, /** @type {string} */ k) => ['mem', e, k], ['get', { sub: p.sub }]);
	const values = [false, true];
	/** @type {any[]} */
	const steps = [...values.flatMap((x) => places.map((_, i) => ({ place: i, value: x }))), { store: 0, value: true }, { key: 'w' }, { place: 3, value: false }, { place: 1, value: false }, { key: 'x' }, { place: 3, value: true }];
	let key = 'x';
	// In the model, the path of $b[page.key] is the one of the current key: the prop number 3 is $b.x, and 4 is $b.w.
	const path = (/** @type {any} */ p) => (p.key ? [key] : p.path);
	const number = (/** @type {number} */ i) => (places[i].key && key === 'w' ? 4 : i);
	const ops = steps.map((st) => [
		st.key ? ((key = st.key), []) : st.store !== undefined
			? { run: ['set', st.store, ['lit', st.value]] }
			: component
				? { run: ['say', ['assign', '=', { prop: number(st.place) }, [], ['lit', st.value]]] }
				: { input: [{ sub: places[st.place].sub }, path(places[st.place]), st.value] },
		...places.map((p) => ({ run: ['say', component ? ['get', { prop: number(places.indexOf(p)) }] : getter({ sub: p.sub, path: path(p) })] }))
	].flat());
	const out = model('store-assignments', {
		dev: true, fixed: true, eager: true, shortSet: false, unwind: true,
		stores: [{ init: true, writable: true }, { init: { obj: 0 }, writable: true }],
		objects: [{ object: [['x', true], ['y', { obj: 1 }], ['w', true]] }, { object: [['z', true]] }],
		subs: [{ inst: 0, ref: { store: 0 } }, { inst: 0, ref: { store: 1 } }],
		props: [...places, { sub: 1, path: ['w'] }].map((p) => [{ sub: p.sub }, p.path]),
		effects: [],
		ops: [[{ run: ['say', getter(places[0])] }, { run: ['say', getter(places[1])] }], ...ops]
	});
	/** @type {string[][]} */
	const expected = out.slice(1).map((/** @type {any[][]} */ events) =>
		events
			.filter(([kind]) => kind !== 'subscribe' && kind !== 'unsubscribe')
			.map(([kind, ...x]) => {
				if (kind === 'threw') throw new Error(`an exception that nothing catches: ${x}`);
				return kind === 'log' ? x[0] : [kind, ...x].join(' ');
			})
	);
	const js = (/** @type {any} */ p, /** @type {number} */ i) => (component ? 'pqrs'[i] : place(p));
	const ui = places.map((p) => `<input type="checkbox" bind:indeterminate={${place(p)}} />`).join('\n');
	const files = {
		'data.js': `import { writable } from 'svelte/store';

const inner = { z: true };
const objects = [{ x: true, y: inner, w: true }];

/** A store that logs the calls of \`set\`, after the change of the properties. */
function logged(id, store) {
	return {
		subscribe: store.subscribe,
		set(v) {
			console.log(\`set \${id} \${objects.includes(v) ? 'object 0' : v}\`);
			store.set(v);
		}
	};
}

export const stores = [logged(0, writable(true)), logged(1, writable(objects[0]))];
/** The assignments and reads of the test. */
export const api = {};
export const reset = () => ((objects[0].x = objects[0].w = inner.z = true), stores[0].set(true), stores[1].set(objects[0]));
`,
		'main.svelte': component
			? `<script>
	import Child from './Child.svelte';
	import { stores, api, reset } from './data.js';

	reset();
	const [a, b] = stores;
	let page = $state({ key: 'x' });
	api.key = (k) => (page.key = k);
	export const used = { api, stores };
</script>

<Child ${places.map((p, i) => `bind:${'pqrs'[i]}={${place(p)}}`).join(' ')} />
<i>{$a}</i><i>{$b.x}</i><i>{$b.y.z}</i><i>{$b[page.key]}</i>
`
			: `<script>
	import { stores, api, reset } from './data.js';

	reset();
	const [a, b] = stores;
	let page = $state({ key: 'x' });
	api.key = (k) => (page.key = k);
	export const used = { api, stores };
	api.read = () => [${places.map(js).join(', ')}];
</script>

${ui}
<i>{$a}</i><i>{$b.x}</i><i>{$b.y.z}</i><i>{$b[page.key]}</i>
`,
		...(component
			? {
					'Child.svelte': `<script>
	import { api } from './data.js';

	let { ${places.map((_, i) => `${'pqrs'[i]} = $bindable()`).join(', ')} } = $props();
	api.assign = [${places.map((_, i) => `(v) => (${'pqrs'[i]} = v)`).join(', ')}];
	api.read = () => [${places.map(js).join(', ')}];
</script>
`
				}
			: {})
	};
	const name = component ? 'component-store' : 'element-store';
	const test = `// Generated by tools/lean-packages/11-bindings-10.js from the Lean model of assignments to store subscriptions
// (formal/lean/SvelteStdlib/Pkg11Bindings10.lean, Annex D, \`store-assignments\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/** Each step, the calls of \`set\`${component ? ' and the value of the assignment' : ''}, and the values of ${places.map((p) => `\`${place(p)}\``).join(', ')} after it. */
const steps = ${rows(steps.map((st, i) => [st, expected[i]]))};

export default defineTest({
	spec: ["bind.runtime.store","bind.runtime.member"${component ? ',"bind.component.set"' : ''}],
	description: "${component ? 'an assignment to a prop bound' : 'an event of an element bound'} to $a calls set of the store once with the value, and one bound to $b.x, $b.y.z or $b[page.key] assigns the property (for the key at that time) and then calls set once with the value of the store (generated from the Lean model of assignments to store subscriptions)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ instance, target, assert, logs, flushSync, window }) {
		const { api, stores } = instance.used;
		logs.length = 0;
		steps.forEach(([step, expected], i) => {
			if (step.key) api.key(step.key);
			else if (step.store !== undefined) stores[step.store].set(step.value);
			else {
${
	component
		? `				const result = api.assign[step.place](step.value);
				console.log(String(result));`
		: `				const input = target.querySelectorAll('input')[step.place];
				input.indeterminate = step.value;
				input.dispatchEvent(new window.Event('change'));`
}
			}
			for (const v of api.read()) console.log(String(v));
			assert.deepEqual(logs.splice(0), expected, \`step \${i} (\${JSON.stringify(step)})\`);
			flushSync();
			const values = expected.slice(-${places.length});
			assert.deepEqual([...target.querySelectorAll('i')].map((el) => el.textContent), values, \`texts after step \${i}\`);${
				component ? '' : "\n\t\t\tassert.deepEqual([...target.querySelectorAll('input')].map((el) => String(el.indeterminate)), values, `elements after step ${i}`);"
			}
		});
	}
});
`;
	return { name, files: { ...files, 'test.js': test } };
}

// ---- keys that a state proxy does not have --------------------------------------------------------

/** The bindings are of o[key] on an element (place 0) and of q[key] on a component (place 1); the machine of the model above gives a state proxy no new keys, so this uses the one of state proxies. */
function newKeyTest() {
	const steps = [
		{ place: 0, key: 'b', value: true },
		{ place: 1, key: 'b', value: 4 },
		{ place: 0, key: 'c', value: true },
		{ place: 1, key: 'c', value: 5 },
		{ place: 0, key: 'b', value: false },
		{ place: 1, key: 'b', value: 6 }
	];
	const o = (/** @type {number} */ i) => ({ var: i });
	const reads = (/** @type {number} */ i) => [...['a', 'b', 'c'].map((k) => ({ print: { get: [o(i), k] } })), { keys: o(i) }];
	const first = [0, 1].map((i) => ({ state: [i, { obj: [['a', i ? 1 : true]] }] }));
	/** @type {{ log: any[][] }} */
	const { log: out } = model('pkg-04-state-08', {
		objs: [],
		fns: [],
		setup: first,
		reactions: [0, 1].map((i) => [{ print: { get: [o(i), 'b'] } }]),
		ops: steps.map((st) => [{ run: { asg: [o(st.place), st.key, st.value] } }, ...reads(st.place)])
	});
	const files = {
		'main.svelte': `<script>
	import Child from './Child.svelte';

	const o = $state({ a: true });
	const q = $state({ a: 1 });
	let key = $state('b');
	export const used = { objects: [o, q], key: (k) => (key = k), child: {} };

	for (const x of [o, q]) $effect(() => console.log(String(x.b)));
</script>

<input type="checkbox" bind:indeterminate={o[key]} />
<Child bind:x={q[key]} child={used.child} />
`,
		'Child.svelte': `<script>
	let { x = $bindable(), child } = $props();
	child.get = () => x;
	child.set = (v) => (x = v);
</script>
`,
		'test.js': `// Generated by tools/lean-packages/11-bindings-10.js from the Lean model of state proxies
// (formal/lean/SvelteReactivity/Pkg04State08.lean, Annex D, \`pkg-04-state-08\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/** Each step, and what the object holds after the assignment (the properties a, b and c, and the keys), then what an effect that reads b logs in the flush. */
const steps = ${rows(steps.map((st, i) => [st, out[i + 1]]))};

const text = (l) => l.map((x) => (Array.isArray(x) ? x : String(x)));

export default defineTest({
	spec: ["bind.runtime.member","bind.component.set"],
	description: "an event of an element bound to o[key], and an assignment to a prop bound to q[key], create the property if the state proxy does not have it, and its readers are updated (generated from the Lean model of state proxies)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ instance, target, assert, logs, flushSync, window }) {
		const { objects, key, child } = instance.used;
		flushSync();
		assert.deepEqual(logs.splice(0), ${JSON.stringify(out[0])}, 'mount');
		steps.forEach(([step, expected], i) => {
			key(step.key);
			flushSync();
			logs.length = 0;
			if (step.place) child.set(step.value);
			else {
				const input = target.querySelector('input');
				input.indeterminate = step.value;
				input.dispatchEvent(new window.Event('change'));
			}
			const object = objects[step.place];
			const got = [object.a, object.b, object.c, Object.keys(object)];
			if (step.place) assert.equal(child.get(), step.value, \`the prop after step \${i}\`);
			flushSync();
			assert.deepEqual(text([...got, ...logs.splice(0)]), text(expected), \`step \${i} (\${JSON.stringify(step)})\`);
			if (!step.place) assert.equal(target.querySelector('input').indeterminate, step.value, \`the element after step \${i}\`);
		});
	}
});
`
	};
	return { name: 'member-new-key', files };
}

// ---- writing --------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
const all = [...cases.map((c) => ({ name: c.name, files: { ...components(c), 'test.js': pageTest(c) } })), storeTest(false), storeTest(true), newKeyTest()];
for (const t of all) for (const [f, text] of Object.entries(t.files)) files.set(`${t.name}/${f}`, text);

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra file ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing file ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different file ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${all.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: wrote ${all.length} tests`);
}
