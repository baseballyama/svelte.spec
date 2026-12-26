#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-09) for snippet parameters with
 * default values and binding patterns, from the Lean model `svelte-model snippet-params`
 * (formal/lean/SvelteRender/Pkg10TemplateTags09*.lean), whose definitions the theorems of the package are
 * about.
 *
 * Every expected value is one of the model: the HTML after the mount and after each click, for each click
 * which elements existed before it (`kept`: their former positions, -1 for a new element), the runs (`+v`)
 * and teardowns (`-v`) of the attachments in each step, the server output, and the names of the exceptions.
 *
 * In a test of the form `kinds` there are several components, each in an error boundary of its own (`modes`
 * `client` and `dev`, the client outside and in development mode), or each rendered by a call of `render`
 * (`server`); the test shows the HTML of each component or the name of its exception. A value that the
 * specification leaves open (snippet.params.defaults-tdz.lazy) must not be shown: such a program is refused.
 *
 *   node tools/lean-packages/10-template-tags-09.js [--check]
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
const KEY = '90-formal-pkg-10-template-tags-09';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * @typedef {{ state?: Record<string, string>, template: string, clicks?: number[] }} Comp
 * @typedef {{ name: string, spec: string[], description: string }} Common
 * @typedef {Common & Comp & { dev?: boolean }} Case
 * @typedef {Common & { mode: 'client' | 'dev' | 'server', kinds: Record<string, string | Comp> }} Kinds
 */

/** The spec ids of the package. */
const S = {
	dflt: 'snippet.params.defaults',
	reactive: 'snippet.params.defaults-reactive',
	tdz: 'snippet.params.defaults-tdz',
	lazy: 'snippet.params.defaults-tdz.lazy',
	pattern: 'snippet.params.destructuring',
	nullish: 'snippet.params.destructuring-nullish'
};

/** What `lib.js` exports: the source and the value in the form of the model. */
/** @type {Record<string, [string, any]>} */
const VALUES = {
	none: ['null', ['null']],
	set: ['new Set([1, 2, 3])', ['iter', [['int', 1], ['int', 2], ['int', 3]]]]
};
const LIB = `export const J = JSON.stringify;

/** An attachment that logs its runs and teardowns. */
export const probe = (v) => () => {
	console.log('+' + v);
	return () => console.log('-' + v);
};

${Object.entries(VALUES).map(([n, [s]]) => `export const ${n} = ${s};\n`).join('')}`;

/** A component that renders one snippet once. @param {string} params @param {string} body @param {string} [args] */
const one = (params, body, args = '') => `{#snippet f(${params})}<i>${body}</i>{/snippet}{@render f(${args})}`;
/** @param {string} s */
const button = (s) => `<button onclick={() => { ${s} }}>x</button>`;

/** The parameters whose default value reads a name that is not initialized: all of them throw where the check exists. */
const TDZ = {
	Later: one('a = b, b = 1', '{a}{b}'),
	LaterPattern: one('a = b, { b }', '{a}{b}', 'undefined, { b: 1 }'),
	InExpression: one('a = 1 + (b || 2), c = 0, b = 1', '{a}{b}{c}'),
	InPattern: one('{ x: [a = b] = [] } = {}, b = 2', '{a}{b}'),
	ComputedKey: one(`{ [k]: a }, k = 'x'`, '{a}{k}', '{ x: 5 }'),
	ShadowsOuter: { state: { n: '9' }, template: one('a = n, n = 1', '{a}{n}') },
	PatternDefault: one('{ a } = b, b = { a: 1 }', '{a}{b.a}'),
	Missing: one('p, a = b, b = 1', '{p}{a}{b}', '1')
};
/** Default values that read later names and are not evaluated, or read only earlier names. */
const NOT_TDZ = {
	NotEvaluated: one('a = J(b), b = 1', '{a}{b}', '5'),
	NotEvaluatedNull: one('a = J(b), b = 1', '[{a}]{b}', 'null, 2'),
	ShortCircuit: one('a = 1 || b, b = 2', '{a}{b}'),
	Earlier: one('a = 1, b = a, { c = b } = {}', '{a}{b}{c}')
};
/** The patterns whose argument is nullish, with a name that is read. */
const NULLISH = {
	ObjectMissing: one('{ a }', '{a}'),
	ObjectNull: one('{ a }', '{a}', 'null'),
	ArrayMissing: one('[a]', '{a}'),
	ArrayNull: one('p, [a]', '{p}{a}', '1, null'),
	InnerDefault: one('{ a = 1 }', '{a}'),
	ObjectRest: one('{ ...r }', '{J(r)}', 'null'),
	ArrayRest: one('[...r]', '{J(r)}', 'undefined'),
	Nested: one('{ a: { b } }', '{b}', '{}'),
	NestedNull: one('[{ b }]', '{b}', '[null]'),
	DefaultNull: one('{ a } = none', '{a}'),
	DefaultNotForNull: one('{ a } = { a: 1 }', '{a}', 'null')
};
/** Patterns with a value that is not nullish. */
const NOT_NULLISH = {
	Number: one('{ a = 1 }', '{a}', '5'),
	Default: one('{ a } = { a: 1 }', '{a}'),
	EmptyArray: one('[a = 2]', '{a}', '[]')
};
/**
 * Default values and patterns that throw. The body reads every name: whether the exception is thrown when no name that is
 * read depends on it differs between the client outside development mode and the other outputs of the reference.
 */
const THROWS = {
	Default: one('a, b = none.x', '{a}{b}', '1'),
	DefaultUnbound: one('a = zz', '{a}'),
	DefaultOfPattern: one('{ a } = none.x', '{a}'),
	NestedObject: one('{ a, b: { c } }', '{a}{c}', '{ a: 1 }'),
	NestedDefault: one('{ x: a = none.x, b }', '{a}{b}', '{ b: 1 }'),
	NestedNull: one('{ a = 1, b: { c } = none }', '{a}{c}', '{}'),
	Element: one('[a, { b }]', '{a}{b}', '[1]'),
	ComputedKey: one('{ a, [none.x]: b }', '{a}{b}', '{ a: 1 }'),
	RestAfterKey: one('{ [none.x]: a, ...r }', '{a}{J(r)}', '{ a: 1 }')
};
/** The same patterns with values for which they complete. */
const COMPLETES = {
	DefaultGiven: one('a, b = none.x', '{a}{b}', '1, 2'),
	DefaultOfPatternGiven: one('{ a } = none.x', '{a}', '{ a: 1 }'),
	NestedObjectGiven: one('{ a, b: { c } }', '{a}{c}', '{ a: 1, b: { c: 2 } }'),
	NestedDefaultGiven: one('{ x: a = none.x, b }', '{a}{b}', '{ x: 0, b: 1 }'),
	ElementGiven: one('[a, { b }]', '{a}{b}', '[1, { b: 2 }]')
};

/** @type {(Case | Kinds)[]} */
const cases = [
	// ---- default values ----
	{
		name: 'defaults', spec: [S.dflt],
		description: 'the default value is used for an undefined and for a missing argument only, and is evaluated in the snippet scope: it reads earlier parameters, which hide outer names, and names around the snippet block',
		state: { n: '1', a: `'outer'`, u: 'undefined' },
		template: `{#snippet f(a, b = a + n, c = [a, b], d = J(c))}<i>[{a}][{b}][{J(c)}][{d}]</i>{/snippet}{@render f(1)}{@render f(1, undefined, u, 'd')}{@render f(2, null, 0, '')}{@render f(3, false)}{@render f(u, 5)}<b>{a}</b>`
	},
	{
		name: 'defaults-not-evaluated', spec: [S.dflt, S.pattern], dev: true,
		description: 'a default value that would throw has no effect when the argument, or the part of a pattern, is not undefined, for example null, an empty string or false',
		template: `{#snippet f(a = none.x, { b = none.x, c: [d = none.x] } = none.x)}<i>[{a}][{b}][{d}]</i>{/snippet}{@render f(1, { b: 2, c: [3] })}{@render f(null, { b: null, c: [null] })}{@render f('', { b: false, c: '0' === '0' ? [0] : [] })}`
	},
	{
		name: 'defaults-reactive', spec: [S.reactive, S.dflt],
		description: 'while the argument is undefined a parameter follows the state that its default value reads, directly and through earlier parameters, and the elements and effects of the body are kept; while it is not undefined the default value has no effect',
		state: { n: '1', u: 'undefined', on: 'true' },
		template: `{#snippet f(a = n * 10, b = a + 1, { c = a + b } = {})}<p {@attach probe(b)}>{a} {b} {c}</p>{#if on}<i>{a}</i>{/if}{/snippet}{@render f(u)}{@render f(5, u)}{@render f(u, 7, { c: 0 })}${button('n += 1')}${button(`u = u === undefined ? 100 : undefined`)}${button('n += 1; u = undefined')}${button('on = !on; n += 1')}`,
		clicks: [0, 1, 0, 1, 1, 2, 3, 3]
	},
	{
		name: 'defaults-reactive-patterns', spec: [S.reactive, S.dflt, S.pattern],
		description: 'the names of a pattern follow the state that the default value of the pattern, and default values and computed keys in it, read, in nested elements and if blocks of the body and in attachments, and the elements are kept',
		state: { n: '1', k: `'x'`, u: 'undefined', on: 'true' },
		template: `{#snippet f({ a, b: { c = a + n } = {}, [k]: d } = { a: n * 10, x: 'dx', y: 'dy' }, [g, ...r] = [k, n, 0], h = J(r) + a)}<p><b {@attach probe(c)}>{a} {c}</b>{#if on}<u {@attach probe(a)}>{d}<i>{g} {J(r)} {h}</i></u>{/if}</p>{/snippet}{@render f(u)}{@render f({ a: 0, x: 'X', y: 'Y' }, [1, 2])}${button('n += 1')}${button(`k = 'y'`)}${button(`u = u === undefined ? { a: 'A', b: { c: 'C' } } : undefined`)}${button('on = !on; n += 1')}`,
		clicks: [0, 1, 0, 2, 0, 2, 3, 3]
	},
	{
		name: 'defaults-array-pattern', spec: [S.dflt, S.pattern],
		description: 'the default value of an array pattern reads an earlier parameter',
		template: '{#snippet f(a, [b] = [a], { c }, [d] = [c + 1])}<i>{a} {b} {c} {d}</i>{/snippet}{@render f(1, undefined, { c: 2 })}{@render f(1, [3], { c: 4 }, [5])}'
	},
	// ---- destructuring ----
	{
		name: 'destructuring', spec: [S.pattern, S.dflt],
		description: 'object and array patterns with nested patterns, default values that read earlier names of the pattern, computed keys, string and numeric keys, elisions and rest elements bind their names as ECMAScript does',
		state: { k: `'key'`, o: '{ a: 1, b: { c: 2, d: [3, 4, 5] }, e: undefined, key: 6, x: 7 }' },
		template:
			'{#snippet f({ a, b: { c, d: [, d, ...ds] }, e = a + c, [k]: v, ...rest })}<i>{a} {c} {d} {J(ds)} {e} {v} {J(rest)}</i>{/snippet}{@render f(o)}' +
			`{#snippet g([a, { b = a, 'c-d': c } = {}, , ...r] = [1], { 0: z, length } = r)}<u>{a} {b} [{c}] {J(r)} [{z}] {length}</u>{/snippet}{@render g()}{@render g([2, { 'c-d': 3 }, 4, 5, 6])}{@render g([null, undefined], 'xy')}` +
			`{#snippet h(k, { [k]: v, [k + 1]: w = k, ...r }, { [v]: y } = { q: 'y' })}<b>{v} {w} {y} {J(r)}</b>{/snippet}{@render h('p', { p: 'q', p1: undefined, s: 1 })}` +
			button(`o = { b: { c: 'c', d: ['x', 'y', 'z'] }, a: 'a', e: 'e', key: null }; k = 'a'`),
		clicks: [0]
	},
	{
		name: 'destructuring-iterable', spec: [S.pattern],
		description: 'an array pattern takes the values of any iterable: a Set, and a string with a rest element',
		template: '{#snippet f([a, , b, c = a], [x, ...y], [...z])}<i>{a} {b} {c} {x} {J(y)} {J(z)}</i>{/snippet}{@render f(set, set, set)}{@render f([1], [2], [])}{@render f(set, "xyz", "xy")}'.replace(/"/g, `'`)
	},
	{
		name: 'destructuring-string', spec: [S.pattern],
		description: 'an array pattern without a rest element takes the characters of a string',
		template: `{#snippet f([a, b, c = 'z'])}<i>{a} {b} {c}</i>{/snippet}{@render f('xy')}`
	},
	{
		name: 'destructuring-nested-array', spec: [S.pattern],
		description: 'an array pattern in an array pattern binds the values of the inner array',
		template: '{#snippet f([a, [b, c = a]], [[...d]] = [[1, 2]])}<i>{a} {b} {c} {J(d)}</i>{/snippet}{@render f([1, [2]])}{@render f([1, [2, 3]], [[4]])}'
	},
	{
		// On the client the result is implementation-defined, as for each blocks and deriveds.
		name: 'destructuring-not-iterable', spec: [S.pattern], mode: 'server',
		description: 'on the server an array pattern throws a TypeError for a value that is not iterable, also for an object with a length',
		kinds: {
			Number: one('[a]', '{a}', '5'),
			Object: one('[a]', '{a}', '{}'),
			ArrayLike: one('[a]', '{a}', '{ length: 1 }'),
			ObjectRest: one('[...a]', '{J(a)}', '{}')
		}
	},
	...['client', 'dev', 'server'].map((mode) => /** @type {Kinds} */ ({
		name: `destructuring-throws-${mode}`, spec: [S.pattern, S.dflt], mode,
		description: `${mode === 'server' ? 'on the server' : `on the client${mode === 'dev' ? ' in development mode' : ''}`} the exception of a default value, of a computed key and of a nested pattern is thrown when all names of the parameters are read, and nothing is thrown when the pattern can be applied`,
		kinds: { ...THROWS, ...COMPLETES }
	})),
	// ---- nullish arguments ----
	...['client', 'dev', 'server'].map((mode) => /** @type {Kinds} */ ({
		name: `nullish-${mode}`, spec: [S.nullish, S.pattern], mode,
		description: `reading a name of a destructuring pattern whose value is undefined or null throws a TypeError ${mode === 'server' ? 'on the server' : `on the client${mode === 'dev' ? ' in development mode' : ''}`}; a default value of the pattern is used for undefined and not for null`,
		kinds: { ...NULLISH, ...NOT_NULLISH }
	})),
	{
		name: 'nullish-update', spec: [S.nullish], mode: 'client',
		description: 'when the argument of a destructuring pattern becomes null or undefined, the update throws a TypeError, and with a default value only for null',
		kinds: {
			ToNull: { state: { o: '{ a: 1 }' }, template: one('{ a }', '{a}', 'o') + button('o = null'), clicks: [0] },
			ToUndefined: { state: { o: '[1]' }, template: one('[a]', '{a}', 'o') + button('o = undefined'), clicks: [0] },
			WithDefault: { state: { o: '{ a: 1 }' }, template: one('{ a } = { a: 2 }', '{a}', 'o') + button('o = undefined'), clicks: [0] }
		}
	},
	// ---- names that are not initialized ----
	...['dev', 'server'].map((mode) => /** @type {Kinds} */ ({
		name: `tdz-${mode}`, spec: [S.tdz], mode,
		description: `a default value or a computed key that reads a later parameter throws a ReferenceError ${mode === 'server' ? 'on the server' : 'on the client in development mode'} when it is evaluated, and has no effect when it is not evaluated`,
		kinds: { ...TDZ, ...NOT_TDZ }
	})),
	{
		name: 'tdz-server-identifier', spec: [S.tdz], mode: 'server',
		description: 'on the server a default value that reads a later parameter without a default value, or its own parameter, throws a ReferenceError',
		kinds: { Identifier: one('a = b, b', '{a}{b}'), IdentifierGiven: one('a = b, b', '{a}{b}', 'undefined, 1'), Own: one('a = a', '{a}') }
	},
	{
		name: 'tdz-dev-identifier', spec: [S.tdz], mode: 'dev',
		description: 'on the client in development mode a default value that reads a later parameter that is an identifier without a default value, or its own parameter, throws a ReferenceError',
		kinds: { Identifier: one('a = b, b', '{a}{b}'), IdentifierGiven: one('a = b, b', '{a}{b}', 'undefined, 1'), Own: one('a = a', '{a}') }
	},
	{
		name: 'tdz-dev-not-evaluated', spec: [S.dflt, S.tdz], mode: 'dev',
		description: 'on the client in development mode a default value that is the name of a later parameter does not throw when the argument, or the part of the pattern, is not undefined',
		kinds: { Argument: one('a = b, b = 1', '{a}{b}', '5'), Part: one('{ x: a = b }, b = 1', '{a}{b}', '{ x: 5 }') }
	},
	{
		name: 'tdz-dev-update', spec: [S.tdz], mode: 'dev',
		description: 'on the client in development mode a default value that reads a later parameter throws a ReferenceError when it is evaluated for the first time in an update',
		kinds: { Update: { state: { u: '5' }, template: one('a = [b].length, b = 1', '{a}{b}', 'u') + button('u = undefined'), clicks: [0] } }
	},
	{
		name: 'tdz-client', spec: [S.lazy], mode: 'client',
		description: 'on the client outside development mode a default value that reads a later parameter does not throw: the body is rendered, and other names have their values',
		kinds: {
			Later: one('a = b, b = 1', '{#if a || true}{b}{/if}'),
			Identifier: one('a = b, b', '{#if a || true}{b}{/if}', 'undefined, 2'),
			LaterPattern: one('a = b, { b }', '{#if a || true}{b}{/if}', 'undefined, { b: 3 }'),
			InPattern: one('{ x: [a = b] = [] } = {}, b = 4', '{#if a || true}{b}{/if}'),
			Update: { state: { u: '5' }, template: one('a = b, b = 1', '{#if a || true}{b}{/if}', 'u') + button('u = undefined'), clicks: [0] },
			...NOT_TDZ
		}
	}
];

// ---- the sources ---------------------------------------------------------------------------------
/** @param {Comp} c */
function sourceOf(c) {
	const used = ['J', 'probe', ...Object.keys(VALUES)].filter((n) => new RegExp(`\\b${n}\\b`).test(c.template));
	const lines = [
		...(used.length ? [`import { ${used.join(', ')} } from './lib.js';`] : []),
		...Object.entries(c.state ?? {}).map(([x, e]) => `let ${x} = $state(${e === 'undefined' ? '' : e});`)
	];
	return `${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${c.template}\n`;
}

/** @param {string | Comp} c @returns {Comp} */
const compOf = (c) => (typeof c === 'string' ? { template: c } : c);

/** @param {Comp} c @param {boolean} dev */
const inputOf = (c, dev) => ({
	fragment: convert(sourceOf(c), { filename: 'main.svelte', runes: true }).component.fragment,
	values: Object.entries(VALUES).map(([n, [, v]]) => [n, v]),
	state: Object.entries(c.state ?? {}),
	dev,
	clicks: c.clicks ?? []
});

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.flatMap((t) =>
	'kinds' in t ? Object.values(t.kinds).map((c) => inputOf(compOf(c), t.mode === 'dev')) : [inputOf(t, !!t.dev)]
);
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['snippet-params'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let at = 0;
for (const t of cases) {
	/** @param {string} why @returns {never} */
	const fail = (why) => { throw new Error(`${t.name}: ${why}`); };
	/** The HTML of a result, or the name of its exception. @param {any} r @returns {string} */
	const shown = (r) => {
		const s = typeof r === 'string' ? r : r.error ?? r.html;
		if (/^model: |unsupported/.test(s) || s.includes('%unspecified%')) fail(s);
		return s;
	};
	/** @type {any[]} */
	const results = outs.slice(at, (at += 'kinds' in t ? Object.keys(t.kinds).length : 1));
	results.forEach((r) => { if (r.error) fail(r.error); });

	/** @type {string[]} */
	const fields = [];
	/** @type {string[]} */
	const body = [];
	let args = '';
	let kind = 'runtime';
	if ('kinds' in t) {
		const names = Object.keys(t.kinds);
		names.forEach((n) => files.set(`${t.name}/${n}.svelte`, sourceOf(compOf(t.kinds[n]))));
		const imports = names.map((n) => `\timport ${n} from './${n}.svelte';\n`).join('');
		/** @param {(r: any) => any} f */
		const html = (f) => q(names.map((n, i) => `<p>${n}: ${shown(f(results[i]))}</p>`).join(''));
		if (t.mode === 'server') {
			kind = 'ssr';
			files.set(
				`${t.name}/main.svelte`,
				`<script>\n\timport { render } from 'svelte/server';\n${imports}\n\tfunction run(component) {\n\t\ttry {\n\t\t\treturn render(component).body;\n\t\t} catch (e) {\n\t\t\treturn e.name;\n\t\t}\n\t}\n</script>\n\n` +
					names.map((n) => `<p>${n}: {@html run(${n})}</p>\n`).join('')
			);
			fields.push(`compileOptions: { runes: true }`, `html: ${html((r) => r.server)}`);
		} else {
			files.set(
				`${t.name}/main.svelte`,
				`<script>\n${imports}</script>\n\n` +
					names.map((n) => `<p>${n}: <svelte:boundary><${n} />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>\n`).join('')
			);
			fields.push(`modes: ['client']`, `compileOptions: ${q({ runes: true, dev: t.mode === 'dev' })}`, `html: ${html((r) => r.steps[0])}`);
			const clicks = names.flatMap((n, i) => (compOf(t.kinds[n]).clicks ?? []).map((b) => [i, b]));
			if (clicks.length) {
				args = 'assert, target, flushSync';
				body.push(
					`for (const [p, b] of ${q(clicks)}) {`,
					`\tflushSync(() => target.querySelectorAll('p')[p].querySelectorAll('button')[b].click());`,
					`}`,
					`assert.htmlEqual(target.innerHTML, ${html((r) => r.steps[r.steps.length - 1])});`
				);
			}
		}
	} else {
		const { server, steps } = results[0];
		for (const s of [server, ...steps]) if (s.error) fail(s.error);
		files.set(`${t.name}/main.svelte`, sourceOf(t));
		fields.push(`compileOptions: ${q({ runes: true, ...(t.dev ? { dev: true } : {}) })}`, `html: ${q(shown(steps[0]))}`, `ssrHtml: ${q(shown(server))}`);
		const logged = steps.some((/** @type {any} */ s) => s.log.length);
		if (logged) body.push(`assert.deepEqual(logs.splice(0).sort(), ${q([...steps[0].log].sort())});`);
		if (steps.length > 1) {
			body.push(
				`const all = () => [...target.querySelectorAll('*')];`,
				`const click = (n, html, kept${logged ? ', log' : ''}) => {`,
				`\tconst before = all();`,
				`\tflushSync(() => target.querySelectorAll('button')[n].click());`,
				`\tassert.htmlEqual(target.innerHTML, html);`,
				`\tassert.deepEqual(all().map((e) => before.indexOf(e)), kept);`,
				...(logged ? [`\tassert.deepEqual(logs.splice(0).sort(), log);`] : []),
				`};`
			);
			(t.clicks ?? []).forEach((n, i) => {
				const [old, now] = [steps[i], steps[i + 1]];
				const kept = now.ids.map((/** @type {number} */ id) => old.ids.indexOf(id));
				body.push(`click(${n}, ${q(shown(now))}, ${q(kept)}${logged ? `, ${q([...now.log].sort())}` : ''});`);
			});
			args = ['assert', 'target', 'flushSync', ...(logged ? ['logs'] : [])].join(', ');
		}
	}
	if ([...files].some(([f, x]) => f.startsWith(`${t.name}/`) && x.includes('./lib.js'))) files.set(`${t.name}/lib.js`, LIB);
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-09.js from the Lean model \`snippet-params\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(t.spec)},\n` +
			`\tdescription: ${q(`${t.description[0].toUpperCase()}${t.description.slice(1)} (generated from the Lean model)`)},\n\tkind: '${kind}',\n` +
			fields.map((f) => `\t${f}`).join(',\n') +
			(body.length ? `,\n\ttest({ ${args} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}` : '') +
			`\n});\n`
	);
}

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
