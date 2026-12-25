#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-01-source-text-05) for the component module, the
 * instance exports object and the evaluation of modules (sec-component-interface,
 * sec-component-structure-runtime, sec-svelte-modules-runtime) from the Lean model of
 * SvelteRender/Pkg01SourceText05*.lean: the command `svelte-model component-modules`, which runs
 * `start` and `perform`, the functions that the theorems are about.
 *
 * A case is a set of files. Their scripts are written here as JavaScript; acorn reads them into the
 * statements of the model, so the model and the reference get the same program. Each statement k of a
 * script is preceded by `item(...)`, which logs its start; the template expressions and the effects
 * log their value (`show`), and `log` logs a value. In the script of a module an effect is written
 * `$effect.root(() => { $effect(() => e); });`; the model flushes after the start and after an import(),
 * as the reference does in a microtask, if a module of the case has effects.
 *
 * - host-*: the entry is a JavaScript or Svelte module, whose exported operations mount components, call
 *   functions and assign to properties; after each operation the log and the DOM of every instance are
 *   compared, and at the end the names of every namespace object and of every instance exports object;
 * - defect-exported-import: a defect of the reference, an expected failure
 *   (tests/adapters/reference.expected-failures.json);
 * - main-*: the entry is a component that binds its children with `bind:this`, mounted, hydrated and
 *   rendered on the server. The order of the outputs of different components is not compared.
 *
 *   node tools/lean-packages/01-source-text-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { Parser, parseExpressionAt } from 'acorn';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-01-source-text-05';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/**
 * A file: `script` is the text of a module or of the module script, `instance` that of the instance
 * script, `texts` the expressions of the template, `children` the component elements after them, each
 * with the variable of its `bind:this`.
 * @typedef {{ script?: string, instance?: string, texts?: string[], children?: Array<[string, string]> }} File
 * @typedef {{ name: string, spec: string[], description: string, files: Record<string, File>, ops?: string[], server?: boolean, xfail?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
const ID = 'source.';

// ---- the model input ------------------------------------------------------------------------------

/** @param {any} n @returns {any} */
function expr(n) {
	switch (n.type) {
		case 'Literal':
			if (typeof n.value === 'number') return { int: { n: n.value } };
			if (typeof n.value === 'string') return { str: { s: n.value } };
			if (typeof n.value === 'boolean') return { bool: { b: n.value } };
			break;
		case 'Identifier':
			return n.name === 'undefined' ? 'undef' : { var: { x: n.name } };
		case 'ChainExpression':
			return expr(n.expression);
		case 'MemberExpression':
			return { mem: { e: expr(n.object), k: n.computed ? n.property.value : n.property.name } };
		case 'BinaryExpression':
			if (n.operator === '+') return { add: { a: expr(n.left), b: expr(n.right) } };
			if (n.operator === '===') return { eq: { a: expr(n.left), b: expr(n.right) } };
	}
	throw new Error(`expression: ${n.type}`);
}
/** @param {any} n @returns {any} */
const init = (n) =>
	n.type === 'ObjectExpression'
		? { obj: { props: n.properties.map((/** @type {any} */ p) => [p.key.name, init(p.value)]) } }
		: { e: { x: expr(n) } };
/** @param {any} s @returns {any} */
function stmt(s) {
	if (s.type !== 'ExpressionStatement') throw new Error(`statement: ${s.type}`);
	const e = s.expression;
	const call = (/** @type {any} */ c, /** @type {any} */ dst) => ({ call: { dst, f: expr(c.callee), args: c.arguments.map(init) } });
	if (e.type === 'CallExpression') return e.callee.name === 'log' ? { act: { a: { log: { e: expr(e.arguments[0]) } } } } : call(e, null);
	if (e.type !== 'AssignmentExpression') throw new Error(`statement: ${e.type}`);
	const l = e.left;
	if (e.operator === '+=') return { act: { a: assign(l, { e: { x: { add: { a: expr(l), b: expr(e.right) } } } }) } };
	if (e.right.type === 'CallExpression') return call(e.right, l.name);
	return { act: { a: assign(l, init(e.right)) } };
}
/** @param {any} l @param {any} v */
const assign = (l, v) => (l.type === 'Identifier' ? { set: { x: l.name, v } } : { setMem: { o: expr(l.object), k: l.property.name, v } });
/** @param {any} s */
const act = (s) => {
	const x = stmt(s);
	if (!x.act) throw new Error('a function of the model calls no function');
	return x.act.a;
};
const word = (/** @type {any} */ n) => n.name ?? n.value;

/** The expression of the effect that the statement creates in an effect root. @param {any} n @returns {any} */
const rootEffect = (n) =>
	n.type === 'ExpressionStatement' && n.expression.callee?.type === 'MemberExpression' && n.expression.callee.object.name === '$effect' && n.expression.callee.property.name === 'root'
		? n.expression.arguments[0].body.body[0].expression.arguments[0].body
		: null;

/** One top-level statement. @param {any} n @param {(f: string) => number} mod @param {boolean} [exported] @returns {any} */
function item(n, mod, exported = false) {
	const specs = (/** @type {string} */ a, /** @type {string} */ b) => n.specifiers.map((/** @type {any} */ s) => [s[a] ? word(s[a]) : 'default', word(s[b])]);
	switch (n.type) {
		case 'ExportNamedDeclaration':
			if (n.declaration) return item(n.declaration, mod, true);
			return n.source ? { exportFrom: { m: mod(n.source.value), specs: specs('local', 'exported') } } : { exportList: { specs: specs('local', 'exported') } };
		case 'ExportAllDeclaration':
			return n.exported ? { exportStarAs: { m: mod(n.source.value), n: word(n.exported) } } : { exportStar: { m: mod(n.source.value) } };
		case 'ExportDefaultDeclaration':
			return { exportDefault: { v: init(n.declaration) } };
		case 'ImportDeclaration':
			return n.specifiers[0]?.type === 'ImportNamespaceSpecifier'
				? { importNs: { m: mod(n.source.value), x: n.specifiers[0].local.name } }
				: { importNamed: { m: mod(n.source.value), specs: specs('imported', 'local') } };
		case 'VariableDeclaration': {
			if (n.declarations.length !== 1) throw new Error('one declarator for each declaration');
			const [d] = n.declarations;
			const text = d.init?.type === 'CallExpression' ? (d.init.callee.name ?? 'raw') : '';
			const r = { $state: 'state', raw: 'raw', $derived: 'derived' }[/** @type {string} */ (text)] ?? 'none';
			const v = r === 'none' ? d.init : d.init.arguments[0];
			return { decl: { const: n.kind === 'const', r, x: d.id.name, v: v ? init(v) : { e: { x: 'undef' } }, exported } };
		}
		case 'FunctionDeclaration': {
			const last = n.body.body.at(-1);
			const ret = last?.type === 'ReturnStatement';
			return {
				func: {
					f: n.id.name,
					params: n.params.map((/** @type {any} */ p) => p.name),
					body: (ret ? n.body.body.slice(0, -1) : n.body.body).map(act),
					ret: ret ? expr(last.argument) : 'undef',
					exported
				}
			};
		}
		case 'ExpressionStatement':
			if (rootEffect(n)) return { effect: { e: expr(rootEffect(n)) } };
			if (n.expression.callee?.name === '$effect') return { effect: { e: expr(n.expression.arguments[0].body) } };
			return { stmt: { s: stmt(n) } };
	}
	throw new Error(`item: ${n.type}`);
}

/** The instance script may export names of the module script. */
const Script = Parser.extend((/** @type {any} */ P) => class extends P { checkLocalExport() {} });
const program = (/** @type {string} */ text) => /** @type {any[]} */ (/** @type {any} */ (Script.parse(text, { ecmaVersion: 'latest', sourceType: 'module' })).body);

/** @param {Case} c */
function input(c) {
	const names = Object.keys(c.files);
	const mod = (/** @type {string} */ s) => {
		const k = names.indexOf(s.replace('./', ''));
		if (k < 0) throw new Error(`${c.name}: ${s}`);
		return k;
	};
	const items = (/** @type {string | undefined} */ text) => program(text ?? '').map((n) => item(n, mod));
	const mods = names.map((f) => {
		const { script, instance, texts } = c.files[f];
		if (program(script ?? '').some((n) => n.expression?.callee?.name === '$effect')) throw new Error(`${c.name}: $effect without a root in ${f}`);
		if (program(instance ?? '').some(rootEffect)) throw new Error(`${c.name}: $effect.root in the instance script of ${f}`);
		return {
			items: items(script),
			comp: f.endsWith('.svelte') ? { items: items(instance), texts: (texts ?? []).map((t) => expr(parseExpressionAt(t, 0, { ecmaVersion: 'latest' }))) } : null
		};
	});
	/** @type {number[]} */
	const insts = [];
	/** The component module that a name of file `f` denotes. @param {string} f @param {string} x @returns {number} */
	const component = (f, x) => {
		for (const n of [...program(c.files[f].script ?? ''), ...program(c.files[f].instance ?? '')])
			for (const s of n.type === 'ImportDeclaration' ? n.specifiers : [])
				if (s.local.name === x) return resolve(mod(n.source.value), s.imported ? word(s.imported) : 'default');
		throw new Error(`${c.name}: ${x} in ${f}`);
	};
	/** @param {number} m @param {string} x @returns {number} */
	const resolve = (m, x) => {
		if (x === 'default' && names[m].endsWith('.svelte')) return m;
		for (const n of program(c.files[names[m]].script ?? '')) {
			if (n.type === 'ExportDefaultDeclaration' && x === 'default') return component(names[m], n.declaration.name);
			for (const s of n.type === 'ExportNamedDeclaration' && n.source ? n.specifiers : []) if (word(s.exported) === x) return resolve(mod(n.source.value), word(s.local));
		}
		throw new Error(`${c.name}: ${x} of ${names[m]}`);
	};
	/** @type {any[]} */
	const ops = [];
	/** @param {any} scope @param {string} file @param {string} dst @param {string} x */
	const create = (scope, file, dst, x) => {
		const m = component(file, x);
		insts.push(m);
		const i = insts.length - 1;
		const e = { var: { x } };
		ops.push(c.server ? { render: { s: scope, e } } : { mount: { s: scope, dst, e, hydrate: false } });
		for (const [child, ref] of c.files[names[m]].children ?? []) create({ inst: { i } }, names[m], ref, child);
	};
	/** The modules have effects, which the reference flushes in a microtask after the evaluation. */
	const effects = names.some((f) => program(c.files[f].script ?? '').some(rootEffect));
	if (effects) ops.push('flush');
	/** The number of operations of the model for the start and for each operation of the case. @type {number[]} */
	const counts = [ops.length];
	for (const o of c.ops ?? []) {
		const before = ops.length;
		const [s] = program(o);
		const e = s.expression;
		const callee = (e.right ?? e).callee;
		if (callee?.name === 'mount' || callee?.name === 'render') create({ mod: { m: 0 } }, names[0], e.left?.name ?? '', (e.right ?? e).arguments[0].name);
		else if (callee?.name === 'flushSync') ops.push('flush');
		else if (e.type === 'ImportExpression') ops.push({ load: { m: mod(e.source.value) } }, ...(effects ? ['flush'] : []));
		else ops.push({ stmt: { s: { mod: { m: 0 } }, x: stmt(s) } });
		counts.push(ops.length - before);
	}
	return { input: { p: { mods, server: !!c.server }, insts, host: 0, ops }, insts, counts, names };
}

// ---- the files ------------------------------------------------------------------------------------

const HELPERS = `const text = (value) => (typeof value === 'function' ? '[function]' : String(value));

/** The statement k of a script starts. */
export const item = (file, script, k) => console.log(\`item \${file} \${script} \${k}\`);

/** A script or a function outputs a value. */
export const log = (value) => console.log(\`log \${text(value)}\`);

/** Expression k of a template or effect is evaluated. */
export const show = (file, k, value) => (console.log(\`show \${file} \${k} \${text(value)}\`), text(value));
`;

/** The statements of a script, each after its log. @param {string} text @param {string} file @param {string} kind @param {number} [effects] */
function marked(text, file, kind, effects = 0) {
	return program(text)
		.map((n, k) => {
			let code = text.slice(n.start, n.end).replace(/^\t+/gm, '');
			if (rootEffect(n)) {
				const b = rootEffect(n);
				code = `$effect.root(() => {\n\t$effect(() => void show('${file}', ${effects++}, ${text.slice(b.start, b.end)}));\n});`;
			} else if (n.type === 'ExpressionStatement' && n.expression.callee?.name === '$effect') {
				const b = n.expression.arguments[0].body;
				code = `$effect(() => void show('${file}', ${effects++}, ${text.slice(b.start, b.end)}));`;
			}
			return `item('${file}', '${kind}', ${k});\n${code}`;
		})
		.join('\n');
}
const indent = (/** @type {string} */ s) => s.split('\n').map((l) => (l ? `\t${l}` : l)).join('\n');
const IMPORT = `import { item, log, show } from './log.js';`;

/** @param {string} name @param {File} f */
function component(name, f) {
	const { script, instance = '', texts = [], children = [] } = f;
	const parts = [];
	if (script !== undefined) parts.push(`<script module>\n${indent(`${IMPORT}\n${marked(script, name, 'module')}`)}\n</script>`);
	parts.push(`<script>\n${indent([script === undefined ? IMPORT : '', instance && marked(instance, name, 'instance', texts.length)].filter(Boolean).join('\n'))}\n</script>`);
	const body = texts.map((t, k) => `<p>{show('${name}', ${k}, ${t})}</p>`);
	parts.push([...body, ...children.map(([c, ref]) => `<${c} bind:this={${ref}} />`)].join('\n'));
	return parts.join('\n\n') + '\n';
}

/** The events of steps of the model as lines of the log. @param {any[]} trace @param {string[]} names @param {number[]} insts */
const lines = (trace, names, insts) =>
	trace.map(([kind, a, b, d]) => (kind === 'item' ? `item ${names[a]} ${b} ${d}` : kind === 'log' ? `log ${a}` : kind === 'modout' ? `show ${names[a]} ${b} ${d}` : `show ${names[insts[a]]} ${b} ${d}`));

/** The lines of a flush are compared without their order. @param {string | undefined} op @param {string[]} l */
const order = (op, l) => (op === 'flushSync()' ? l.sort() : l);

/** @type {Map<string, string>} */
const files = new Map();

// ---- cases ----------------------------------------------------------------------------------------
/** @param {string} name @param {string[]} spec @param {string} description @param {Record<string, File>} files @param {string[]} ops @param {Partial<Case>} [more] */
const add = (name, spec, description, files, ops, more = {}) => cases.push({ name, spec: spec.map((s) => ID + s), description, files, ops, ...more });

add(
	'host-named-exports',
	['interface.named-exports', 'interface.default-export', 'interface.module-exports-not-instance'],
	'The named exports of component modules: declarations, lists with other names and string names, re-exports with a from clause, star exports (without default) and namespaces, and none for a component without a module script; the values are live, and no instance has them as properties',
	{
		'main.svelte.js': {
			script: `import * as all from './All.svelte';
import * as plain from './Plain.svelte';
import All, { count, increment as inc, Other } from './All.svelte';
import { fromAll } from './lib.js';
let a;
let b;
log(all.count + ' ' + all.total + ' ' + all.renamed + ' ' + all.viaImport + ' ' + all.fromLib + ' ' + all.starred + ' ' + all.lib.starred);
log(all.nothing);
log(all.default === All);
log(all.Other === plain.default);
log(Other === All);`
		},
		'All.svelte': {
			script: `import { value as imported } from './lib.js';
import Plain from './Plain.svelte';
export const total = 42;
export let count = 0;
export function increment(by) { count += by; hidden += 1; return hidden; }
let hidden = 10;
export { hidden as renamed, hidden as 'a name' };
export { imported as viaImport, Plain as Other };
export { value as fromLib, bump as bumpLib } from './lib.js';
export { default as lost } from './lib.js';
export * from './star.js';
export * as lib from './star.js';`,
			instance: `let hidden = 'instance';
let total = 'own';
export { hidden };
export function own() { return total; }`,
			texts: ['hidden', 'count']
		},
		'Plain.svelte': { instance: `export const only = 1;`, texts: ['only'] },
		'lib.js': { script: `export let value = 'v';\nexport function bump() { value += '!'; }\nexport default 'default of lib';\nexport { count as fromAll } from './All.svelte';` },
		'star.js': { script: `export const starred = 's';\nexport const total = 'shadowed';\nexport default 'default of star';` }
	},
	[
		'a = mount(All)',
		'b = mount(All)',
		'inc(5)',
		"log(count + ' ' + all.count + ' ' + fromAll + ' ' + all.renamed)",
		'all.bumpLib()',
		"log(all.fromLib + ' ' + all.viaImport + ' ' + all.lost)",
		"log(a.hidden + ' ' + a.total + ' ' + a.count + ' ' + a.increment + ' ' + b.renamed)",
		"log(a === b)"
	]
);

add(
	'host-export-star-names',
	['interface.named-exports', 'module.evaluation'],
	'Star exports of component modules and Svelte modules in a cycle: a name that two modules export with different bindings is no export, a name that reaches one binding on two ways is one',
	{
		'main.svelte.js': {
			script: `import * as c from './C.svelte';
import * as x from './x.svelte.js';
import * as y from './y.js';
log(c.one + ' ' + c.both + ' ' + c.two + ' ' + c.shared);
log(x.one + ' ' + x.shared + ' ' + y.shared + ' ' + y.two);
log(c.default === x.C);`
		},
		'C.svelte': { script: `export * from './x.svelte.js';\nexport * from './y.js';\nexport { shared } from './y.js';`, texts: ['1'] },
		'x.svelte.js': { script: `export let one = $state(1);\nexport const both = 'x';\nexport * from './z.js';\nexport * from './C.svelte';\nexport { default as C } from './C.svelte';` },
		'y.js': { script: `export const both = 'y';\nexport const two = 2;\nexport * from './z.js';` },
		'z.js': { script: `export const shared = 'z';` }
	},
	[]
);

add(
	'host-evaluated-once',
	['module-script.once', 'instance-script.per-instance', 'interface.default-export'],
	'The module script of a component that three modules import is evaluated once, in order and before its importers; the instance script of each instance is evaluated once, in order and before its template; the instances share the module bindings and not the instance bindings',
	{
		'main.svelte.js': {
			script: `import First from './Counter.svelte';
import Second from './second.js';
import { default as Third, total } from './third.svelte.js';
let a;
let b;
let c;
let d;
log(First === Second);
log(Second === Third);`
		},
		'Counter.svelte': {
			script: `let created = 0;
log('module');
export const total = $state({ n: 0 });
created += 100;`,
			instance: `log('before');
created += 1;
const id = created;
let own = $state(id);
total.n += 1;
export { id, own, created };
$effect(() => own);
log(id);`,
			texts: ['id', "own + ''"]
		},
		'second.js': { script: `import C from './Counter.svelte';\nlog('second');\nexport default C;` },
		'third.svelte.js': { script: `log('third');\nexport { default, total } from './Counter.svelte';` }
	},
	['a = mount(First)', 'b = mount(Second)', 'c = mount(Third)', "log(a.id + ' ' + b.id + ' ' + c.id + ' ' + a.created + ' ' + total.n)", 'b.own = 7', 'flushSync()', "import('./Counter.svelte')", 'd = mount(First)', "log(a.own + ' ' + b.own + ' ' + d.own)"]
);

add(
	'host-module-evaluation',
	['module.evaluation', 'module-script.once'],
	'Svelte modules in a diamond and in a cycle are evaluated once, dependencies first; their exports, a default export included, are live bindings, and the runes have their meaning; a dynamic import evaluates only what was not evaluated',
	{
		'main.svelte.js': {
			script: `import { n, up, twice } from './counter.svelte.js';
import name, { obj } from './left.svelte.js';
import * as right from './right.svelte.js';
let view;
log(n + ' ' + name + ' ' + right.label);
log(obj === right.obj);`
		},
		'counter.svelte.js': {
			script: `log('counter');
export let n = 1;
let hidden = $state(1);
const double = $derived(hidden + hidden);
export function up(by) { n += by; hidden += by; return double; }
export function twice() { return double; }`
		},
		'left.svelte.js': { script: `import { twice } from './counter.svelte.js';\nimport { label } from './right.svelte.js';\nlog('left');\nlog(label);\nexport { obj } from './right.svelte.js';\nexport default 'left' + label;` },
		'right.svelte.js': { script: `import * as left from './left.svelte.js';\nimport { n as start } from './counter.svelte.js';\nlog('right');\nexport const label = 'right' + start;\nexport const obj = $state({ v: start });` },
		'late.svelte.js': { script: `import { obj } from './right.svelte.js';\nlog('late');\nobj.v = 'changed by late';` }
	},
	['up(4)', 'log(n)', 'view = twice()', 'log(view)', "import('./late.svelte.js')", 'log(right.obj.v)', "import('./late.svelte.js')", 'log(obj.v)']
);

add(
	'host-module-effects',
	['module.evaluation', 'module.state-sharing'],
	'Effects that Svelte modules create in an effect root run after the evaluation of the modules, with the values of that time, and again when a state or a derived of their own or of another module that they read has changed; a module that is imported dynamically is no exception',
	{
		'main.svelte.js': {
			script: `import { box, bump } from './state.svelte.js';
import './watch.svelte.js';
log('main');
bump(10);`
		},
		'state.svelte.js': {
			script: `let hidden = $state(1);
const double = $derived(hidden + hidden);
$effect.root(() => { $effect(() => double); });
export const box = $state({ v: 1, in: { t: 'x' } });
log('state');
export function bump(by) { hidden += by; }`
		},
		'watch.svelte.js': {
			script: `import { box as watched } from './state.svelte.js';
$effect.root(() => { $effect(() => watched.v); });
log('watch');
$effect.root(() => { $effect(() => watched.in.t + watched.v); });
watched.v = 2;`
		},
		'late.svelte.js': { script: `import { box } from './state.svelte.js';\n$effect.root(() => { $effect(() => box.in.t); });\nlog(box.v);` }
	},
	['bump(2)', 'flushSync()', 'bump(0)', 'flushSync()', "box.in = { t: 'y' }", 'flushSync()', 'box.v = 5', 'flushSync()', "import('./late.svelte.js')", "box.in.t = 'z'", 'flushSync()']
);

add(
	'host-instance-exports-read',
	['interface.instance-export-value', 'interface.instance-export-functions', 'interface.instance-export-module-binding'],
	'The properties of instance exports objects: states, raw states, deriveds and variables have their current value, constants their value, functions act on their own instance, and a specifier of a module binding reads the current value of the module variable; reads in a template, in a derived and in an effect are dependencies',
	{
		'main.svelte.js': {
			script: `import Counter from './Counter.svelte';
import Reader from './Reader.svelte';
import { target } from './shared.svelte.js';
let a;
let b;
let r;
let v;`
		},
		'shared.svelte.js': { script: `export const target = $state({ of: undefined });` },
		'Counter.svelte': {
			script: `let clicks = 0;\nexport function click() { clicks += 1; tracked += 10; }\nlet tracked = $state(0);`,
			instance: `let n = $state(1);
let big = $state.raw({ v: 1 });
let plain = 'p';
const twice = $derived(n + n);
export const constant = { k: 'c' };
export function add(by, text) { n += by; plain += text; log(n); return twice; }
export function replace(v) { big = { v: v }; }
export { n, big, plain, twice as double, clicks, tracked };`,
			texts: ['n', 'clicks']
		},
		'Reader.svelte': {
			instance: `import { target } from './shared.svelte.js';
const seen = $derived(target.of?.double + ':' + target.of?.tracked);
$effect(() => target.of?.n + seen);`,
			texts: ['target.of?.n', "target.of?.double + '!'", 'target.of?.big.v', 'target.of?.tracked', 'target.of?.constant.k', 'target.of?.add', 'seen']
		}
	},
	[
		'a = mount(Counter)',
		'b = mount(Counter)',
		'r = mount(Reader)',
		'target.of = a',
		'flushSync()',
		"log(a.n + ' ' + a.big.v + ' ' + a.plain + ' ' + a.double + ' ' + a.constant.k + ' ' + a.clicks + ' ' + a.tracked)",
		"v = a.add(2, 'q')",
		"log(v + ' ' + a.n + ' ' + a.plain + ' ' + a.double + ' ' + b.n + ' ' + b.plain)",
		'flushSync()',
		"b.add(5, '')",
		'flushSync()',
		'a.replace(9)',
		'flushSync()',
		"log(a.big.v + ' ' + b.big.v)",
		'log(a.add === b.add)',
		'log(a.constant === a.constant)'
	]
);
cases.at(-1).files['main.svelte.js'].script += `\nimport { click } from './Counter.svelte';`;
cases.at(-1).ops?.push('click()', "log(a.clicks + ' ' + b.clicks + ' ' + a.tracked)", 'flushSync()');

add(
	'host-instance-exports-assign',
	['interface.instance-export-assign-state', 'interface.instance-export-value'],
	'An assignment to a property of the instance exports object is the assignment to the state in the instance script: an object becomes a deeply reactive proxy for $state and not for $state.raw, also if the state is declared with const, and the instance and other readers update',
	{
		'main.svelte.js': {
			script: `import Child from './Child.svelte';
import Reader from './Reader.svelte';
import { target } from './shared.svelte.js';
let a;
let b;
let r;
const given = { x: 1, in: { y: 2 } };
let v;`
		},
		'shared.svelte.js': { script: `export const target = $state({ of: undefined });` },
		'Child.svelte': {
			instance: `let deep = $state({ x: 0, in: { y: 0 } });
let raw = $state.raw({ x: 0 });
const fixed = $state({ x: 0 });
const flat = $state.raw(0);
const sum = $derived(deep.x + deep.in.y);
export function set(v) { deep = v; }
export function get() { return deep; }
export function isDeep(v) { return deep === v; }
export function isRaw(v) { return raw === v; }
export { deep as 'the-state', deep as state, raw, sum, fixed, flat as 'flat state', flat };`,
			texts: ['deep.x', 'deep.in.y', 'raw.x', 'sum', 'fixed.x', 'flat']
		},
		'Reader.svelte': { instance: `import { target } from './shared.svelte.js';`, texts: ['target.of?.state.in.y', 'target.of?.sum', 'target.of?.raw.x'] }
	},
	[
		'a = mount(Child)',
		'b = mount(Child)',
		'r = mount(Reader)',
		'target.of = a',
		'flushSync()',
		'a.state = given',
		'flushSync()',
		'v = a.isDeep(given)',
		'log(v)',
		'a.state.in.y = 7',
		'flushSync()',
		'log(given.in.y)',
		'b.set(given)',
		'flushSync()',
		'b.state = a.state',
		'flushSync()',
		'v = a.get()',
		'log(v === b.state)',
		'b.state.x = 30',
		'flushSync()',
		'a.raw = given',
		'flushSync()',
		'v = a.isRaw(given)',
		'log(v)',
		'log(b.raw.x)',
		'a.fixed = given',
		'a.flat = 4',
		'flushSync()',
		'a.fixed.x += 1',
		'flushSync()',
		"log(given.x + ' ' + a.fixed.x + ' ' + a.flat + ' ' + b.fixed.x)"
	]
);

add(
	'host-module-state-shared',
	['module.state-sharing', 'module.evaluation', 'module-script.once'],
	'A state of a Svelte module is one source for every importer: what one importer writes to the exported proxy, itself and in depth, every component that reads it shows, also through a re-export, a namespace and a proxy that is a property of another',
	{
		'main.svelte.js': {
			script: `import A from './A.svelte';
import B from './B.svelte';
import { store } from './store.svelte.js';
import { other } from './again.js';
let a;
let a2;
let b;
log(store === other.link);`
		},
		'store.svelte.js': { script: `export const store = $state({ n: 1, in: { t: 'x' } });\nexport function reset() { store.n = 0; }\nlet count = $state(5);\nexport function bump() { count += 1; }\nexport function read() { return count; }\nexport const view = $state({ store: store });` },
		'again.js': { script: `import * as ns from './store.svelte.js';\nexport { store as again } from './store.svelte.js';\nexport const other = { link: ns.store };` },
		'A.svelte': { instance: `import { store } from './store.svelte.js';\n$effect(() => store.n);\nexport function inc() { store.n += 1; }`, texts: ['store.n', 'store.in.t'] },
		'B.svelte': { script: `import * as all from './store.svelte.js';`, instance: `import { again } from './again.js';\nexport function deep(v) { again.in.t = v; }\nexport function whole(v) { all.store.in = v; }`, texts: ['again.n + again.in.t', 'all.view.store.in.t', '0'] }
	},
	['a = mount(A)', 'a2 = mount(A)', 'b = mount(B)', 'a.inc()', 'flushSync()', "b.deep('y')", 'flushSync()', "b.deep('y')", 'flushSync()', "b.whole({ t: 'z' })", 'flushSync()', "store.in.t = 'w'", 'flushSync()', 'a2.inc()', 'store.n += 10', 'flushSync()', 'log(other.link.n)']
);

add(
	'host-instance-exports-module-state',
	['interface.instance-export-module-binding', 'interface.instance-export-assign-state', 'module-script.once'],
	'An export specifier of the instance script that names a state of the module script reads its current value in every instance, and an assignment through one instance sets it for all; a specifier can also name an import, of the module script or of the instance script, and a constant state of the module script',
	{
		'main.svelte.js': { script: `import Child from './Child.svelte';\nlet a;\nlet b;` },
		'Child.svelte': {
			script: `import { value } from './lib.js';\nlet shared = $state(1);\nconst kept = $state({ v: 1 });`,
			instance: `import { other } from './lib.js';\nexport { shared as 'shared state', shared as common, value, other as second, kept };\nexport function up() { shared += 1; }`,
			texts: ['shared', 'kept.v']
		},
		'lib.js': { script: `export const value = 'v';\nexport const other = 'o';` }
	},
	['a = mount(Child)', 'b = mount(Child)', "log(a.value + ' ' + b.second)", 'a.kept.v = 2', 'flushSync()', 'b.kept = { v: 3 }', 'flushSync()', 'a.kept.v += 1', 'flushSync()', 'log(b.kept.v)', 'a.up()', "log(a.common + ' ' + b.common)", 'flushSync()', 'b.common = 10', 'flushSync()', 'log(a.common)']
);

add(
	'defect-exported-import',
	['interface.instance-export-module-binding', 'interface.instance-export-value'],
	'An export specifier of the instance script that names an import: the property reads the current value of the imported binding, also after the module that exports it has changed it',
	{
		'main.svelte.js': { script: `import Child from './Child.svelte';\nimport { next } from './lib.js';\nlet a;` },
		'Child.svelte': {
			script: `import { value } from './lib.js';`,
			instance: `import { value as other } from './lib.js';\nexport { value, other };`,
			texts: ['0']
		},
		'lib.js': { script: `export let value = 1;\nexport function next() { value += 1; }` }
	},
	['a = mount(Child)', "log(a.value + ' ' + a.other)", 'next()', "log(a.value + ' ' + a.other)"]
);

const MAIN = {
	'host.js': { script: `import Main from './main.svelte';\nlet app;` },
	'main.svelte': {
		script: `import Child from './Child.svelte';\nexport const ofModule = 1;`,
		instance: `import { Named } from './named.js';
let first = $state();
let second = $state.raw();
export function set(v) { first.n = v; }
export function add(v) { second.box.v += v; }
export function look() { return first.n + ' ' + second.n + ' ' + second.label + ' ' + first.ofChild; }`,
		texts: ['first?.n', 'second?.box.v', 'first === second', 'Child === Named'],
		children: /** @type {Array<[string, string]>} */ ([['Child', 'first'], ['Named', 'second']])
	},
	'named.js': { script: `export { default as Named } from './Child.svelte';` },
	'Child.svelte': {
		script: `export const ofChild = 'module';`,
		instance: `let n = $state(11);
let box = $state({ v: 'v' });
export const label = 'label';
log(label + n);
export { n, box };`,
		texts: ['n', 'box.v']
	}
};
add(
	'main-bind-this',
	['interface.default-export', 'interface.instance-export-value', 'interface.instance-export-assign-state', 'interface.instance-export-functions', 'interface.module-exports-not-instance', 'instance-script.per-instance'],
	'The default export given to mount and to hydrate creates an instance; bind:this gives the instance exports object of each child, whose states the parent reads reactively and assigns',
	MAIN,
	['app = mount(Main)', 'app.set(5)', 'flushSync()', "app.add('w')", 'flushSync()']
);
add(
	'main-render',
	['interface.default-export', 'instance-script.per-instance', 'module-script.once'],
	'The default export given to render of svelte/server creates an instance: the instance script of each component is evaluated once, in order, before its template is output',
	MAIN,
	['render(Main)'],
	{ server: true }
);

// ---- generation -----------------------------------------------------------------------------------

const inputs = cases.map(input);
/** @type {any[]} */
const outputs = JSON.parse(execFileSync(BIN, ['component-modules'], { input: JSON.stringify(inputs.map((i) => i.input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (!Array.isArray(outputs)) throw new Error(JSON.stringify(outputs));

const HEAD = `// Generated by tools/lean-packages/01-source-text-05.js from the Lean model
// (formal/lean/SvelteRender/Pkg01SourceText05.lean, \`component-modules\`). Do not edit: regenerate.
`;

cases.forEach((c, k) => {
	const { insts, counts, names } = inputs[k];
	const o = outputs[k];
	/** The steps of the model for each operation of the case. */
	const steps = [{ trace: o.steps.slice(0, counts[0] + 1).flatMap((/** @type {any} */ s) => s.trace), shown: o.steps[counts[0]].shown }];
	let at = counts[0] + 1;
	for (const n of counts.slice(1)) {
		const part = o.steps.slice(at, at + n);
		steps.push({ trace: part.flatMap((/** @type {any} */ s) => s.trace), shown: part.at(-1).shown });
		at += n;
	}
	/** The texts of the templates of the instances. @param {any} s */
	const dom = (s) => s.shown.map((/** @type {any[]} */ l, /** @type {number} */ i) => l.slice(0, c.files[names[insts[i]]].texts?.length ?? 0));
	const write = (/** @type {string} */ f, /** @type {string} */ text) => files.set(`${c.name}/${f}`, text);
	const options = `\tspec: ${JSON.stringify(c.spec)},\n\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n\tkind: 'runtime',\n\tcompileOptions: { runes: true },`;
	write('log.js', HELPERS);
	for (const f of names) {
		if (f === 'host.js') continue;
		const file = c.files[f];
		if (f.endsWith('.svelte')) write(f, component(f, file));
		else if (f !== 'main.svelte.js') write(f, `${IMPORT}\n${marked(file.script ?? '', f, 'module')}\n`);
	}
	if (names[0] === 'main.svelte.js') {
		const namespaces = names.slice(1);
		const instanceNames = [...new Set([...o.keys.flat(), ...o.exports.flat()])].filter((n) => n !== 'default').sort();
		const vars = (c.ops ?? []).flatMap((s) => /^(\w+) = mount/.exec(s)?.[1] ?? []);
		const ops = (c.ops ?? []).map((s) => {
			const m = /^(\w+) = mount\((.*)\)$/.exec(s);
			return m ? `() => {\n\t\tconst exports = create(${m[2]});\n\t\tflushSync();\n\t\t${m[1]} = exports;\n\t\tflushSync();\n\t}` : s.startsWith('import(') ? `() => ${s}` : `() => {\n\t\t${s};\n\t}`;
		});
		write(
			'main.svelte.js',
			`import { mount, flushSync } from 'svelte';
${IMPORT}
${marked(c.files[names[0]].script ?? '', names[0], 'module')}
${namespaces.map((f, i) => (/late/.test(f) ? '' : `import * as namespace${i} from './${f}';\n`)).join('')}
const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
${ops.map((x) => `\t${x}`).join(',\n')}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ ${namespaces.flatMap((f, i) => (/late/.test(f) ? [] : [`'${f}': Object.keys(namespace${i}).sort()`])).join(', ')} });
/** The names among \`names\` that are properties of each instance exports object. */
export const properties = (names) => [${vars.join(', ')}].map((exports) => names.filter((name) => name in exports));
`
		);
		const table = steps.slice(1).map((s, i) => `\t\t\t${JSON.stringify([c.ops?.[i], order(c.ops?.[i], lines(s.trace, names, insts)), dom(s)])}`);
		const keys = Object.fromEntries(namespaces.flatMap((f, i) => (/late/.test(f) ? [] : [[f, [...o.keys[i + 1]].sort()]])));
		const properties = insts.map((m) => instanceNames.filter((n) => o.exports[m].includes(n)));
		write(
			'test.js',
			`${HEAD}import { defineTest } from '#harness';

export default defineTest({
${options}
	modes: ['client'],
	async test({ assert, module, logs }) {
		assert.deepEqual(logs, ${JSON.stringify(lines(steps[0].trace, names, insts))});
		assert.deepEqual(module.keys(), ${JSON.stringify(keys)});
		const steps = [
${table.join(',\n')}
		];
		for (const [i, [name, expected, texts]] of steps.entries()) {
			logs.length = 0;
			const result = module.ops[i]();
			if (result) await result;
			// the order of the effects of different instances is not compared
			if (name === 'flushSync()') logs.sort();
			assert.deepEqual(logs, expected, name);
			assert.deepEqual(module.texts(), texts, name);
		}
		assert.deepEqual(module.properties(${JSON.stringify(instanceNames)}), ${JSON.stringify(properties)});
	}
});
`
		);
		return;
	}
	// the entry is the component main.svelte, the first instance
	const comps = [...new Set(insts)];
	const own = (/** @type {any} */ s) => Object.fromEntries(comps.filter((m) => m !== insts[0]).map((m) => [names[m], lines(s.trace.filter((/** @type {any[]} */ t) => (t[0] === 'out' ? insts[t[1]] === m : t[0] === 'log' || t[1] === m)), names, insts)]));
	const html = (/** @type {any} */ s) => dom(s).flat().map((/** @type {string} */ t) => `<p>${t}</p>`).join('');
	if (c.server) {
		const all = { trace: steps.flatMap((s) => s.trace) };
		const texts = steps[1].trace.filter((/** @type {any[]} */ t) => t[0] === 'out').map((/** @type {any[]} */ t) => `<p>${t[3]}</p>`).join('');
		write('test.js', `${HEAD}import { defineTest } from '#harness';

export default defineTest({
${options}
	modes: ['server'],
	html: ${JSON.stringify(texts)},
	testServer({ assert, logs }) {
		assert.deepEqual(logs.filter((line) => !line.includes('main.svelte') && !line.includes('named.js')), ${JSON.stringify(own(all)['Child.svelte'])});
		assert.deepEqual(logs.filter((line) => line.includes('main.svelte')), ${JSON.stringify(lines(all.trace, names, insts).filter((l) => l.includes('main.svelte')))});
	}
});
`);
		return;
	}
	write('test.js', `${HEAD}import { defineTest } from '#harness';

export default defineTest({
${options}
	modes: ['client', 'hydrate'],
	html: ${JSON.stringify(html(steps[1]))},
	test({ target, assert, flushSync, logs, instance }) {
		assert.deepEqual(logs.filter((line) => !line.includes('main.svelte') && !line.includes('named.js') && !line.includes('module')), ${JSON.stringify(own(steps[1])['Child.svelte'])});
${steps.slice(2).map((s, i) => `\t\t${(c.ops?.[i + 1] ?? '').replace('app.', 'instance.')};${/flushSync/.test(c.ops?.[i + 1] ?? '') ? `\n\t\tassert.htmlEqual(target.innerHTML, ${JSON.stringify(html(s))});` : ''}`).join('\n')}
		assert.ok(!('ofModule' in instance) && !('ofChild' in instance));
	}
});
`);
});

const names = cases.map((c) => c.name);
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
