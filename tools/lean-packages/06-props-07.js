#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-06-props-07) for the object that a rest property
 * or the identifier form of `$props()` binds (chapter 6) from the Lean model.
 *
 * The expected values are those that `svelte-model pkg-06-props-07` computes
 * (formal/lean/SvelteReactivity/Pkg06Props07*.lean, formal/lean/SvelteRender/Pkg06Props07*.lean): what
 * the template of the child shows after the mount and after each step, and the console lines. Families:
 *
 * - contents-*: props.rest.contents;
 * - identifier-*: props.identifier.contents;
 * - reactive-*: props.rest.reactive;
 * - readonly-*: props.rest.readonly;
 * - reassign-*: props.rest.reassign; the compile tests take their diagnostics from
 *   `check-assignments`, `pkg-04-state-03` and `check-props`.
 *
 * The scripts and the model input come from one description of each case. The component element is given
 * to the model as the abstract syntax that it constructs from its own parse of the source text
 * (`svelte-model ast`).
 *
 * Known defects of the reference that the cases avoid, because tests of 06-props have them as expected
 * failures: a numeric key stays visible on the client (contents-numeric runs on the server only), and a
 * member read `rest.x` that is not computed ignores an assignment to the variable (the reassign-* cases
 * read `rest['x']`).
 *
 *   node tools/lean-packages/06-props-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { cpMap, esConverter, extInput } from '../lean-check/es.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-06-props-07';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');
/** Runs a command of the model on an array of inputs. @param {string} cmd @param {any[]} input @returns {any[]} */
function model(cmd, input) {
	const out = JSON.parse(execFileSync(BIN, [cmd], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${cmd}: ${out.error}`);
	return out;
}

// ---- the syntax trees --------------------------------------------------------------------------

/** The nodes that the model erases itself (ts.erase.static) and `esConverter` would remove. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The syntax trees of the statements of the scripts and of the JavaScript fragments of the template,
 *  and the keys of the properties of the object patterns that are not computed. @param {string} source */
function syntaxOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const cp = cpMap(source);
	const { conv } = esConverter(cp);
	/** @type {any[]} */
	const trees = [];
	/** @type {any[]} */
	const keys = [];
	const patterns = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(patterns);
		if (!n || typeof n !== 'object') return;
		if (n.type === 'ObjectPattern')
			for (const q of n.properties) {
				if (q.type !== 'Property' || q.computed) continue;
				const k = q.key;
				const key = k.type === 'Identifier' ? { name: { n: k.name } } : typeof k.value === 'string' ? { string: { value: k.value } } : { number: { text: String(k.value) } };
				keys.push({ sp: { start: cp[q.start], stop: cp[q.end] }, key });
			}
		for (const k of Object.keys(n)) if (k !== 'metadata' && k !== 'loc') patterns(n[k]);
	};
	const js = (/** @type {any} */ n) => {
		patterns(n);
		trees.push(unmark(conv(mark(n))));
	};
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return { trees, keys };
}
// ---- values, expressions and operations: the JavaScript text and the model input ---------------
/** @typedef {{ js: string, model: any }} Part */
/** A value: a primitive, undefined, or an object literal. @param {any} v @returns {Part} */
const val = (v) => (v && v.js ? v : v === undefined ? { js: 'undefined', model: { undef: true } } : typeof v === 'object' && v !== null ? { js: JSON.stringify(v), model: { props: Object.entries(v).map(([k, x]) => [k, val(x).model]) } } : { js: JSON.stringify(v), model: v });
/** A member access; with `computed`, in brackets for every key. @param {string} k @param {boolean} [computed] */
const at = (k, computed) => (!computed && /^[A-Za-z_][\w$]*$/.test(k) ? `.${k}` : `[${JSON.stringify(k)}]`);
/** @param {string} x @returns {Part} */
const v = (x) => ({ js: x, model: { var: x } });
/** @param {any} x @returns {Part} */
const c = (x) => ({ js: val(x).js, model: { val: val(x).model } });

/** A step is a list of operations of the parent, and of the child (`child`), in one event handler. @typedef {{ js: string | ((x: string, computed: boolean) => string), model: any, child?: boolean }} Act */
/** @param {string} x @param {any} w @returns {Act} */
const assign = (x, w) => ({ js: `${x} = ${val(w).js};`, model: { assign: [x, val(w).model] } });
/** @param {string} x @param {string} k @param {any} w @returns {Act} */
const set = (x, k, w) => ({ js: `${x}${at(k)} = ${val(w).js};`, model: { set: [x, [], k, val(w).model] } });
/** @param {string} x @param {string} k @returns {Act} */
const del = (x, k) => ({ js: `delete ${x}${at(k)};`, model: { del: [x, [], k] } });
/** An assignment to a property of the object, which logs its exception. @param {string} k @param {any} w @returns {Act} */
const write = (k, w) => ({ js: (x, m) => `attempt(() => { ${x}${at(k, m)} = ${val(w).js}; });`, model: { write: [k, val(w).model] }, child: true });
/** @param {string} k @param {number} n @returns {Act} */
const plus = (k, n) => ({ js: (x, m) => `attempt(() => { ${x}${at(k, m)}${n === 1 ? '++' : ` += ${n}`}; });`, model: { add: [k, n] }, child: true });
/** @param {any} w @returns {Act} */
const reassign = (w) => ({ js: (x) => `${x} = ${val(w).js};`, model: { reassign: val(w).model }, child: true });

/** What the child reads: `js` is an expression whose value is a String. @typedef {{ js: (x: string, computed: boolean) => string, model: any }} Read */
/** @param {string} k @returns {Read} */
const get = (k) => ({ js: (x, m) => `show(${x}${at(k, m)})`, model: { get: k } });
/** @param {string} k @returns {Read} */
const has = (k) => ({ js: (x) => `show(${JSON.stringify(k)} in ${x})`, model: { has: k } });
/** @type {Read} */
const keys = { js: (x) => `show(Object.keys(${x}))`, model: { keys: true } };
/** The value, and whether the property is enumerable and configurable ([[Writable]] is false on the client, but the object of server rendering is an ordinary one, props.server.fallback). @param {string} k @returns {Read} */
const desc = (k) => ({ js: (x) => `show(desc(${x}, ${JSON.stringify(k)}))`, model: { desc: k } });
/** @type {Read} */
const copy = { js: (x) => `show(Object.entries({ ...${x} }))`, model: { copy: true } };
/** The same read through another variable that holds the object that the declaration created. @param {Read} r @returns {Read} */
const alias = (r) => ({ js: (_, m) => r.js('alias', m), model: { alias: r.model } });
/** A read in an event handler. @param {Read} r @returns {Act} */
const log = (r) => ({ js: (x, m) => `console.log(${r.js(x, m)});`, model: { handler: r.model }, child: true });

/**
 * @typedef {object} Case
 * @property {string} name
 * @property {string[]} spec
 * @property {string} description
 * @property {'identifier' | Array<[string, string]>} target the keys of the pattern, which has a rest property
 * @property {Array<[string, 'state' | 'raw' | 'plain', any]>} vars
 * @property {string} tag the attributes of the element
 * @property {string} content the content of the element
 * @property {Part[]} exprs
 * @property {Read[]} reads
 * @property {Act[][]} steps
 * @property {{ props: Part }} [mount]
 * @property {Part} [parent] an expression that the parent shows
 * @property {boolean} [accessors]
 * @property {boolean} [dev]
 * @property {string[]} [modes]
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} description @param {Partial<Case>} k */
const add = (name, spec, description, k) => cases.push({ name, spec: spec.map((s) => `props.${s}`), description, target: 'identifier', vars: [], tag: '', content: '', exprs: [], reads: [], steps: [], ...k });
/** An object with accessor properties that log their name, and a data property. */
const ACCESSORS = {
	part: { js: "{ get a() { console.log('get a'); return 1; }, get b() { console.log('get b'); return 2; }, c: 3 }", model: { ext: 1 } },
	objs: [
		{ kind: 'other', proto: null, props: [] },
		{ kind: 'plain', proto: 0, props: [['a', { get: 0, set: null }], ['b', { get: 1, set: null }], ['c', { value: 3 }]] }
	],
	fns: [{ logRet: ['get a', 1] }, { logRet: ['get b', 2] }]
};
/** The two forms: key, target, name in descriptions. @type {Array<[string, Case['target'], string]>} */
const FORMS = [['rest', [['name', 'a']], 'the rest object'], ['identifier', 'identifier', 'the object of the identifier form']];

// ---- props.rest.contents -----------------------------------------------------------------------
add('contents-keys', ['rest.contents'], 'The rest object has every prop whose key the pattern does not name, with a shorthand, a renamed and a string key, in the order of the props object: Get, in, Object.keys, property descriptors and spread', {
	target: [['name', 'a'], ['name', 'b'], ['string', 'c-d'], ['name', 'absent']], vars: [['n', 'state', 1], ['s', 'state', { e: 2, a: 3 }]], tag: 'z="1" a="2" f={n} {...s} c-d="4" b={n} e-f="5" g={null}', exprs: [v('n'), v('s'), c(null)],
	reads: [keys, copy, ...['z', 'a', 'f', 'e', 'c-d', 'b', 'e-f', 'g', 'absent', 'other'].flatMap((k) => [get(k), has(k), desc(k)])],
	steps: [[assign('n', 2)], [set('s', 'b', 6), set('s', 'absent', 7)], [set('s', 'h', 8)], [del('s', 'e')]]
});
add('contents-numeric', ['rest.contents'], 'A numeric key of the pattern excludes the property whose key is the canonical String of the number', {
	target: [['number', '1'], ['string', '2'], ['number', '0x10']], vars: [['o', 'plain', { 1: 'one', 2: 'two', 3: 'three', 16: 'sixteen', '0x10': 'text', x: 'x' }]], tag: '{...o}', exprs: [v('o')], reads: [keys, ...['1', '2', '3', '16', '0x10', 'x'].flatMap((k) => [get(k), has(k)])], modes: ['server']
});
add('contents-string-number', ['rest.contents'], 'A string key of the pattern that is an array index excludes the property', {
	target: [['string', '1']], vars: [['o', 'plain', { 1: 'one', 2: 'two', x: 'x' }]], tag: '{...o}', exprs: [v('o')], reads: [keys, ...['1', '2', 'x'].flatMap((k) => [get(k), has(k)])]
});
add('contents-bind', ['rest.contents', 'rest.reactive'], 'A prop that is passed with bind: is a property of the rest object, which follows the binding, unless the pattern names it', {
	target: [['name', 'b']], vars: [['x', 'state', 1], ['y', 'state', 2]], tag: 'bind:value={x} bind:b={y} c="3"', exprs: [v('x'), v('y')], reads: [keys, copy, get('value'), get('b'), has('b')], steps: [[assign('x', 4), assign('y', 5)]]
});
add('contents-content', ['rest.contents'], 'The rest object has the snippet of the content and the snippets of the element, and no implementation-reserved key', {
	target: [['name', 'a']], tag: 'a="1" b="2"', content: 'text{#snippet s()}x{/snippet}', reads: [keys, get('children'), get('s'), get('b'), ...['$$slots', '$$events', '$$legacy'].flatMap((k) => [get(k), has(k), desc(k)])]
});
add('contents-children-excluded', ['rest.contents'], 'A pattern that names children excludes the snippet of the content from the rest object', {
	target: [['name', 'children']], tag: 'a="1"', content: 'text', reads: [keys, get('children'), has('children'), desc('children')]
});
add('contents-hidden-getter', ['rest.contents'], 'Object.keys, in and the reads of a key that the pattern names do not call its getter in a spread object', {
	target: [['name', 'a']], vars: [['o', 'plain', ACCESSORS.part]], tag: '{...o}', exprs: [v('o')], accessors: true, reads: [has('a'), get('a'), desc('a'), get('c')], steps: [[log(get('b'))], [log(get('a')), log(desc('a'))]]
});

// ---- props.identifier.contents -----------------------------------------------------------------
add('identifier-contents', ['identifier.contents'], 'The object of the identifier form has every prop in the order of the props object: Get, in, Object.keys, property descriptors and spread', {
	vars: [['n', 'state', 1], ['s', 'state', { e: 2, a: 3 }]], tag: 'z="1" a="2" f={n} {...s} c-d="4" $a="5"', exprs: [v('n'), v('s')], reads: [keys, copy, ...['z', 'a', 'f', 'e', 'c-d', '$a', 'other'].flatMap((k) => [get(k), has(k), desc(k)])],
	steps: [[assign('n', 2)], [set('s', 'h', 8)], [del('s', 'a')]]
});
add('identifier-content', ['identifier.contents'], 'The object of the identifier form has the snippet of the content as children, which a spread attribute does not replace, and no implementation-reserved key', {
	vars: [['o', 'plain', { children: 1, a: 1 }]], tag: '{...o} b="2"', content: '<b>x</b>{#snippet s()}x{/snippet}', exprs: [v('o')], reads: [keys, get('children'), has('children'), get('s'), get('a'), ...['$$slots', '$$events', '$$legacy'].flatMap((k) => [get(k), has(k), desc(k)])]
});
add('identifier-no-content', ['identifier.contents'], 'Without content that counts, children is not a key; the attribute children is the prop', { tag: 'a="1"', content: ' <!-- c --> ', reads: [keys, get('children'), has('children')] });
for (const [key, target, what] of FORMS)
	add(`${key === 'rest' ? 'contents' : 'identifier'}-children-snippet`, [`${key}.contents`], `A snippet block children of the content is the property children of ${what}, which a spread attribute does not replace`, {
		target, vars: [['o', 'plain', { children: 1, b: 1 }]], tag: '{...o}', content: '{#snippet children(x)}{x}{/snippet}', exprs: [v('o')], reads: [keys, get('children'), has('children'), desc('children'), get('b')]
	});
add('identifier-children-attribute', ['identifier.contents'], 'The attribute children is a property of the object of the identifier form', { tag: 'children="1"', reads: [keys, get('children'), has('children')] });
add('identifier-mount', ['identifier.contents'], 'The object of the identifier form of a root instance has the properties of the props option of mount', {
	vars: [['o', 'plain', { b: 1, a: null }]], mount: { props: v('o') }, reads: [keys, copy, get('a'), get('b'), get('c'), has('c')]
});

// ---- props.rest.reactive -----------------------------------------------------------------------
for (const [key, target, what] of FORMS) {
	add(`reactive-${key}`, ['rest.reactive'], `Reads of ${what} follow a state variable, a raw state variable, text with state, and the properties of a spread state proxy, also one that is added later or that overrides an earlier attribute`, {
		target, vars: [['n', 'state', 1], ['r', 'raw', 1], ['s', 'state', { b: 1 }]], tag: 'n={n} r={r} t="{n}-{r}" o="attribute" {...s}', exprs: [v('n'), v('r'), v('s')],
		reads: [...['n', 'r', 't', 'o', 'b', 'c'].map(get), has('c')], steps: [[assign('n', 2)], [assign('r', 2)], [set('s', 'b', 2)], [set('s', 'c', 3)], [set('s', 'o', 'spread')], [del('s', 'o'), del('s', 'c')], [assign('s', { c: 4 })]]
	});
	add(`reactive-keys-${key}`, ['rest.reactive', 'rest.contents'], `A child that only lists the keys of ${what} sees a property that is added to a spread state proxy, or removed from it`, {
		target, vars: [['s', 'state', { b: 1 }]], tag: 'x="1" {...s}', exprs: [v('s')], reads: [keys], steps: [[set('s', 'c', 3)], [del('s', 'b')], [set('s', 'a', 1)], [del('s', 'c')]]
	});
	add(`reactive-mount-${key}`, ['rest.reactive'], `Reads of ${what} follow the properties of a state proxy that is the props option of mount`, {
		target, vars: [['s', 'state', { a: 1, b: 1 }]], mount: { props: v('s') }, reads: [keys, get('b'), get('c'), has('c')], steps: [[set('s', 'b', 2)], [set('s', 'c', 3)], [del('s', 'b')]]
	});
	add(`reactive-time-${key}`, ['rest.reactive'], `A read of ${what} in an event handler gives the value at the time of the read, also before the change is flushed`, {
		target, vars: [['n', 'state', 1], ['s', 'state', {}]], tag: 'n={n} {...s}', exprs: [v('n'), v('s')], reads: [get('n')],
		steps: [[assign('n', 2), log(get('n')), assign('n', 3), log(get('n')), set('s', 'b', 1), log(has('b')), log(get('b')), log(keys)], [log(get('n'))]]
	});
}

// ---- props.rest.readonly -----------------------------------------------------------------------
for (const [key, target, what] of FORMS)
	for (const dev of [true, false])
		add(`readonly-${key}-${dev ? 'dev' : 'production'}`, ['rest.readonly'], `An assignment, a compound assignment and an update of a property of ${what}, which exists, is bound, is reserved or does not exist, throw ${dev ? 'props_rest_readonly in development mode' : 'a TypeError in production mode'} and change nothing`, {
			target, dev, vars: [['n', 'state', 1], ['x', 'state', 1]], tag: 'a="1" n={n} bind:x={x}', exprs: [v('n'), v('x')], reads: [keys, get('n'), get('x'), get('new')], parent: v('x'), modes: ['client', 'hydrate'],
			steps: [[write('n', 5), log(get('n'))], [write('x', 5), log(get('x'))], [plus('x', 1), plus('n', 2), log(get('x')), log(get('n'))], [write('new', 1), log(has('new'))], [write('a', 2), write('$$slots', 1)], [assign('n', 2), assign('x', 2)], [write('n', undefined), write('x', undefined)]]
		});

// ---- props.rest.reassign -----------------------------------------------------------------------
for (const [key, target, what] of FORMS)
	add(`reassign-${key}`, ['rest.reassign'], `An assignment to the variable of ${what} changes the variable only: the template is not updated, later reads give the new object, whose properties can be assigned, and another variable still holds the object of the props; a template expression that another change evaluates again reads the new object`, {
		target, vars: [['n', 'state', 1]], tag: 'n={n} x="old"', exprs: [v('n')], reads: [keys, get('x'), get('n'), alias(get('n')), alias(get('x'))],
		steps: [
			[log(get('x')), reassign({ x: 'new', n: 'new' }), log(get('x')), log(keys), log(alias(get('x'))), log(alias(keys))], [write('x', 'written'), log(get('x')), log(alias(get('x')))], [assign('n', 2)], [assign('n', 3)], [reassign({ x: 'newer' }), log(get('x')), log(get('n')), log(alias(get('n')))]
		]
	});
/** @type {Array<{ name: string, description: string, source: string }>} */
const statics = FORMS.map(([key, target]) => {
	const x = key === 'rest' ? 'rest' : 'props';
	return {
		name: `reassign-${key}-compile`,
		description: `Every form of assignment to the ${key === 'rest' ? 'rest' : 'identifier-form'} binding, at the top level of the script, in functions and in the template, which reads the variable, compiles without an error or a warning`,
		source: `<script>\n\tlet ${pattern(target, x)} = $props();\n\t${x} = { x: 1 };\n\t${x} ??= {};\n\texport function f() {\n\t\t[${x}] = [{}];\n\t\t({ x: ${x} } = { x: 1 });\n\t\t[...${x}] = [1];\n\t\t${x}++;\n\t\tfor (${x} of [1]);\n\t}\n</script>\n\n<p title={${x}.x}>{${x}}</p>\n<button onclick={() => (${x} = {})}>x</button>\n<input bind:value={${x}} />\n`
	};
});

// ---- the source texts --------------------------------------------------------------------------
/** The target of the props declaration, with the name `x` for the object. @param {Case['target']} t @param {string} x */
function pattern(t, x) {
	return t === 'identifier' ? x : `{ ${t.map(([form, k], i) => (form === 'name' ? (i === 1 ? `${k}: k${i}` : k) : `${form === 'number' ? k : JSON.stringify(k)}: k${i}`)).join(', ')}, ...${x} }`;
}
const HELPERS = {
	show: "const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);",
	desc: 'const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === \'function\' ? \'[object]\' : d.value, d.enumerable, d.configurable] : null; };',
	attempt: "const attempt = (f) => { try { f(); } catch (e) { console.log(JSON.stringify(e instanceof TypeError ? 'TypeError' : e.message.split('\\n')[0])); } };"
};
const varOf = (/** @type {Case} */ k) => (k.target === 'identifier' ? 'props' : 'rest');
/** The operations of the child: maximal lists of adjacent operations in a step. @param {Case} k */
const handlers = (k) => k.steps.flatMap(groups).filter((g) => g[0].child);
/** @param {Act[]} step */
function groups(step) {
	/** @type {Act[][]} */
	const out = [];
	for (const a of step) {
		const last = out[out.length - 1];
		if (last && !!last[0].child === !!a.child) last.push(a);
		else out.push([a]);
	}
	return out;
}
/** @param {Case} k */
function child(k) {
	const x = varOf(k);
	const computed = k.name.startsWith('reassign');
	const hs = handlers(k);
	const reads = k.reads.map((r) => `<p>{${r.js(x, computed)}}</p>`).join('\n');
	const acts = hs.map((g) => `() => { ${g.map((a) => (typeof a.js === 'string' ? a.js : a.js(x, computed))).join(' ')} }`);
	const used = reads + acts.join('');
	const lines = [`let ${pattern(k.target, x)} = $props();`];
	if (/\balias\b/.test(used)) lines.push(`const alias = ${x};`);
	for (const [n, text] of Object.entries(HELPERS)) if (used.includes(`${n}(`)) lines.push(text);
	if (hs.length) lines.push(`const acts = [\n\t\t${acts.join(',\n\t\t')}\n\t];`, 'export function act() {\n\t\tacts.shift()();\n\t}');
	return `<script>\n${lines.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${reads}\n`;
}
/** @param {Case} k */
function main(k) {
	const lines = [...(k.mount ? ["import { mount } from 'svelte';"] : []), "import Child from './Child.svelte';"];
	for (const [x, kind, init] of k.vars) lines.push(`${kind === 'plain' ? 'const' : 'let'} ${x} = ${kind === 'plain' ? val(init).js : `${kind === 'raw' ? '$state.raw' : '$state'}(${val(init).js})`};`);
	const calls = handlers(k).length > 0;
	if (calls) lines.push('let child;');
	if (k.steps.length) lines.push(`const steps = [\n\t\t${k.steps.map((s) => `() => { ${groups(s).map((g) => (g[0].child ? 'child.act();' : g.map((a) => a.js).join(' '))).join(' ')} }`).join(',\n\t\t')}\n\t];`);
	const next = k.steps.length ? '<button onclick={() => steps.shift()()}>next</button>\n' : '';
	const tag = `${k.tag ? ` ${k.tag}` : ''}${calls ? ' bind:this={child}' : ''}`;
	const element = k.mount ? `<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling, props: ${k.mount.props.js} })}>mount</button><div></div>` : k.content ? `<Child${tag}>${k.content}</Child>` : `<Child${tag} />`;
	return `<script>\n${lines.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${next}${k.parent ? `<i>{${k.parent.js}}</i>\n` : ''}${element}\n`;
}

// ---- the model ---------------------------------------------------------------------------------
const sources = cases.map(main);
const converted = sources.map((s) => convert(s, { runes: true }));
const parsed = await runAst(cases.map((_, i) => astItem(sources[i], { fragments: converted[i].syntax.fragments })), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
const outs = model('pkg-06-props-07', cases.map((k, i) => {
	const a = parsed[i];
	if (!a.ok) throw new Error(`${k.name}: the model rejects the source text: ${JSON.stringify(a.error)}`);
	return {
		...(k.mount ? { mount: { props: k.mount.props.model } } : { component: a.component }),
		// the text of a numeric key is ToString of its value (PropNameOf, step 4)
		target: typeof k.target === 'string' ? k.target : k.target.map(([form, key]) => [form, form === 'number' ? String(Number(key)) : key]),
		dev: !!k.dev,
		exprs: k.exprs.map((e) => [e.js, e.model]),
		...(k.accessors ? { objs: ACCESSORS.objs, fns: ACCESSORS.fns } : { objs: [ACCESSORS.objs[0]] }),
		vars: k.vars.map(([x, kind, init]) => [x, kind, val(init).model]),
		reads: [...k.reads.map((r) => r.model), ...(k.parent ? [{ parent: k.parent.model }] : [])],
		steps: k.steps.map((s) => s.map((a) => a.model))
	};
}));
{
	const RUNES = { runes: true };
	const warnings = warningCodes(ROOT);
	const conv = statics.map((s) => convert(s.source, RUNES));
	const syntax = statics.map((s) => syntaxOf(s.source));
	const diagnostics = [
		model('check-assignments', statics.map((s, i) => ({ ...extInput(conv[i], s.source), trees: syntax[i].trees }))),
		model('pkg-04-state-03', statics.map((_, i) => ({ component: conv[i].component, trees: syntax[i].trees, runes: true }))),
		model('check-props', statics.map((s, i) => ({ ...codesInput(conv[i], s.source, RUNES, { filename: 'main.svelte', warnings }), ...syntax[i] })))
	];
	for (const out of diagnostics) out.forEach((o, i) => { if (!o.diagnostics || o.diagnostics.length) throw new Error(`${statics[i].name}: ${JSON.stringify(o)}`); });
}

// ---- the files ---------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
const HEAD = `// Generated by tools/lean-packages/06-props-07.js from the Lean model\n`;
const count = (/** @type {string} */ name) => (stats[name.split('-')[0]] = (stats[name.split('-')[0]] ?? 0) + 1);
const escape = (/** @type {string} */ s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
/** The text that `show` gives for a result of the model. @param {any} x */
const text = (x) => JSON.stringify(x);
cases.forEach((k, i) => {
	/** @type {{ views: any[][], logs: string[][] }} */
	const o = outs[i];
	count(k.name);
	const values = (/** @type {any[]} */ view) => [...(k.parent ? [String(view[k.reads.length])] : []), ...view.slice(0, k.reads.length).map(text)];
	const lines = (/** @type {string[]} */ ls) => ls.map((l) => { try { return JSON.parse(l); } catch { return l; } });
	const state = `[...target.querySelectorAll('i, p')].map((e) => e.textContent)`;
	const parse = (/** @type {string} */ n) => `${n}.map((l) => { try { return JSON.parse(l); } catch { return l; } })`;
	const first = values(o.views[0]);
	const body = [];
	if (k.mount) body.push(`\t\ttarget.querySelector('button${k.steps.length ? ' + button' : ''}').click();`, '\t\tflushSync();');
	body.push(`\t\tassert.deepEqual(${state}, ${JSON.stringify(first)});`);
	if (k.accessors) body.push(`\t\tassert.deepEqual(logs, ${JSON.stringify(lines(o.logs[0]))});`);
	if (k.steps.length)
		body.push(
			`\t\tfor (const [values, lines] of [\n${k.steps.map((_, n) => `\t\t\t${JSON.stringify([values(o.views[n + 1]), lines(o.logs[n + 1])])}`).join(',\n')}\n\t\t]) {`,
			`\t\t\tlogs.length = 0;\n\t\t\ttarget.querySelector('button').click();\n\t\t\tflushSync();\n\t\t\tassert.deepEqual(${state}, values);\n\t\t\tassert.deepEqual(${parse('logs')}, lines);\n\t\t}`
		);
	const html = (k.steps.length ? '<button>next</button>' : '') + first.map((x, n) => (k.parent && n === 0 ? `<i>${x}</i>` : `<p>${escape(x)}</p>`)).join('');
	const args = ['target', 'assert', ...(k.steps.length || k.mount ? ['flushSync'] : []), ...(k.steps.length || k.accessors ? ['logs'] : [])];
	const modes = k.mount ? ['client'] : k.modes;
	files.set(`${k.name}/Child.svelte`, child(k));
	files.set(`${k.name}/main.svelte`, sources[i]);
	files.set(
		`${k.name}/test.js`,
		`${HEAD}// (formal/lean/SvelteRender/Pkg06Props07Command.lean, Annex D, \`pkg-06-props-07\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(k.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${k.description} (generated from the Lean model)`)},\n` +
			`\tkind: 'runtime',\n\tcompileOptions: ${JSON.stringify({ runes: true, ...(k.dev ? { dev: true } : {}) })}` +
			(modes ? `,\n\tmodes: ${JSON.stringify(modes)}` : '') +
			(k.mount ? '' : `,\n\thtml: ${JSON.stringify(html)}`) +
			(modes?.[0] === 'server' ? '' : `,\n\n\ttest({ ${args.join(', ')} }) {\n${body.join('\n')}\n\t}`) +
			`\n});\n`
	);
});
for (const s of statics) {
	count(s.name);
	files.set(`${s.name}/main.svelte`, s.source);
	files.set(
		`${s.name}/test.js`,
		`${HEAD}// (formal/lean/SvelteStatic/Pkg06Props07.lean, Annex D, \`check-assignments\`, \`pkg-04-state-03\`, \`check-props\`). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\n` +
			`export default defineTest({\n\tspec: ["props.rest.reassign"],\n\tdescription: ${JSON.stringify(`${s.description} (generated from the Lean model)`)},\n\tkind: 'compile',\n\tcompileOptions: { runes: true },\n\twarnings: []\n});\n`
	);
}
if (files.size !== 3 * cases.length + 2 * statics.length) throw new Error('two cases have the same name');

let failed = false;
const old = new Set(fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((d) => d.isFile()).map((d) => path.relative(OUT, path.join(d.parentPath, d.name))) : []);
for (const [f, content] of files) {
	const file = path.join(OUT, f);
	old.delete(f);
	if (check) {
		if (!fs.existsSync(file) || fs.readFileSync(file, 'utf8') !== content) {
			failed = true;
			console.error(`different or missing: ${NAME}/${f}`);
		}
		continue;
	}
	fs.mkdirSync(path.dirname(file), { recursive: true });
	fs.writeFileSync(file, content);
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
console.log(`${NAME}: ${cases.length + statics.length} tests (${Object.entries(stats).map(([k, n]) => `${k} ${n}`).join(', ')})${check ? ' checked' : ''}`);
if (failed) process.exit(1);
