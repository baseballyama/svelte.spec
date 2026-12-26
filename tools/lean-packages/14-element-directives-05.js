#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-05) for ApplyAction
 * (spec/14-element-directives/01-use-directive.md, sec-applyaction) from the Lean model.
 *
 * A test has several cases. A case is a component with one element, in an `{#if}` block and
 * optionally in an error boundary, that has `use:` directives; it is mounted, and then operations
 * change variables, remove the element (with or without outros), show it again during its outros, or
 * unmount the component. What is compared after each step is what `svelte-model apply-action`
 * computes (formal/lean/SvelteRender/Pkg14ElementDirectives05*.lean: `run`, the function that the
 * theorems are about): the evaluations of the parameter expressions, the calls of the actions and of
 * `update` and `destroy` with the this values and arguments, whether the element is still in the
 * document at each call, the exception that the step throws, whether the element is in the document
 * after it, and at the end the exceptions that the boundary handled. The abstract syntax of the
 * inputs is what the model constructs from its own parse of the source text (`svelte-model ast`).
 *
 * The this value of the call of an action whose name has no separator is implementation-defined and
 * is not shown, unless it is an object with a tag.
 *
 *   node tools/lean-packages/14-element-directives-05.js [--check]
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
const NAME = '90-formal-pkg-14-element-directives-05';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `use`: the directives of the element. `vars`: the variables of the script that change, and `consts`
 * those that do not, each an expression of JavaScript and of the tiny language of the model, in which
 * a function is `{fn: 'label', ret: value}` or `{fn: 'label', throws: 'message'}`. `ops`: the
 * operations: an object of new values of variables, `hide`, `outroEnd`, `resume` or `unmount`.
 * `outros`: the number of outro transitions of the element and its content.
 * @typedef {{ title: string, use: string, vars?: Record<string, string>, consts: Record<string, string>, ops: Array<string | Record<string, string>>, boundary?: boolean, outros?: number, legacy?: boolean }} Case
 */
/** @type {Array<{ name: string, spec: string[], description: string, cases: Case[] }>} */
const tests = [];

/** An action with a payload whose functions are labelled. @param {string} l @param {string} [extra] */
const act = (l, extra = '') =>
	`{fn: '${l}', ret: {tag: '${l}', update: {fn: 'update'}, destroy: {fn: 'destroy'}${extra}}}`;
/** An action without a payload. @param {string} l */
const plain = (l) => `{fn: '${l}'}`;

tests.push({
	name: 'names',
	spec: ['use.name.member', 'use.name.optional', 'use.name.computed', 'use.call', 'use.nullish'],
	description: 'Property accesses, optional and computed, in the names of actions, with the this value of the call',
	cases: [
		{
			title: 'separators and keys',
			use: `use:o.m={ev(x)} use:o.p.q use:o.m-x={ev(x)} use:o.1 use:o.é.r use:o.$_9 use:o?.m use:o.p?.q-r use:o.m. use:o..m`,
			vars: { x: '1' },
			consts: {
				o: `{tag: 'o', fn: 'o', m: ${act('m')}, 'm-x': ${act('mx')}, '1': ${plain('one')}, $_9: ${plain('dollar')}, 'é': {tag: 'e', r: ${plain('r')}}, p: {tag: 'p', q: ${plain('q')}, 'q-r': ${plain('qr')}}}`
			},
			ops: [{ x: '2' }, 'hide']
		},
		{
			title: 'an optional access on undefined or null',
			use: `use:a use:n?.b={ev(x)} use:o.z?.b use:n?.b.c.d use:z?.b-c use:o?.none={ev(x)} use:c`,
			vars: { x: '1' },
			consts: { a: plain('a'), c: plain('c'), n: 'undefined', z: 'null', o: `{tag: 'o', z: null}` },
			ops: [{ x: '2' }, 'hide']
		},
		{
			title: 'an access on undefined',
			use: `use:a use:n.b={ev(x)} use:c`,
			vars: { x: '1' },
			consts: { a: act('a'), c: act('c'), n: 'undefined' },
			ops: ['hide']
		},
		{
			title: 'an access on null after an optional one, in a boundary',
			use: `use:a use:o?.z.b use:c`,
			consts: { a: act('a'), c: act('c'), o: `{tag: 'o', z: null}` },
			boundary: true,
			ops: []
		}
	]
});

const calls = {
	title: 'arguments',
	use: `use:a use:b={ev(x)} use:c={ev(u)}`,
	vars: { x: '1', u: 'undefined' },
	consts: { a: plain('a'), b: plain('b'), c: plain('c') },
	ops: [{ x: '2' }, 'hide']
};
const thrown = (/** @type {boolean} */ boundary) => [
	{
		title: `the parameter expression throws${boundary ? ', in a boundary' : ''}`,
		use: `use:a use:b={ev(n.p)} use:c`,
		consts: { a: act('a'), b: act('b'), c: act('c'), n: 'undefined' },
		boundary,
		ops: ['hide']
	},
	{
		title: `the action throws${boundary ? ', in a boundary' : ''}`,
		use: `use:a={ev(x)} use:b={ev(x)} use:c`,
		vars: { x: '1' },
		consts: { a: act('a'), b: `{fn: 'b', throws: 'boom'}`, c: act('c') },
		boundary,
		ops: ['hide']
	}
];
tests.push({
	name: 'call',
	spec: ['use.call', 'use.not-callable'],
	description: 'The arguments of the call, and exceptions of the parameter expression, the action and the call of a value that is not callable, without and with an error boundary',
	cases: [
		calls,
		...thrown(false),
		...thrown(true),
		...['1', `''`, 'false', `{tag: 'object'}`].map((v, i) => ({
			title: `the action is ${v}`,
			use: `use:a use:b={ev(x)} use:c`,
			vars: { x: '1' },
			consts: { a: act('a'), b: v, c: act('c') },
			boundary: i % 2 === 1,
			ops: ['hide']
		}))
	]
});

tests.push({
	name: 'no-action',
	spec: ['use.nullish', 'use.return.ignored', 'use.update.absent'],
	description: 'Action references that are undefined or null, and return values that are ignored',
	cases: [
		{
			title: 'undefined and null',
			use: `use:u use:z use:u={ev(x)} use:z={ev(x)} use:a={ev(x)}`,
			vars: { x: '1' },
			consts: { u: 'undefined', z: 'null', a: act('a') },
			ops: [{ x: '2' }, 'hide']
		},
		{
			title: 'falsy values and values without update and destroy',
			use: ['undefined', 'null', '0', `''`, 'false', '1', `'text'`, '{}', `{tag: 'falsy', update: 0, destroy: null}`, plain('fn')]
				.map((_, i) => `use:r.r${i}={ev(x)}`)
				.join(' '),
			vars: { x: '1' },
			consts: {
				r: `{tag: 'r', ${['undefined', 'null', '0', `''`, 'false', '1', `'text'`, '{}', `{tag: 'falsy', update: 0, destroy: null}`, plain('fn')].map((v, i) => `r${i}: {fn: 'r${i}', ret: ${v}}`).join(', ')}}`
			},
			ops: [{ x: '2' }, { x: '{}' }, 'hide']
		},
		{
			title: 'no value, only update, only destroy',
			use: `use:a use:b={ev(x)} use:b use:c={ev(x)} use:c`,
			vars: { x: '1' },
			consts: {
				a: act('a'),
				b: `{fn: 'b', ret: {tag: 'b', update: {fn: 'update'}}}`,
				c: `{fn: 'c', ret: {tag: 'c', destroy: {fn: 'destroy'}}}`
			},
			ops: [{ x: '2' }, 'hide']
		}
	]
});

const comparison = (/** @type {boolean} */ legacy) => ({
	title: `values that are equal or not${legacy ? ' in legacy mode' : ''}`,
	use: `use:a={ev(x % 3)} use:b={ev([x, o][1])} use:c={ev(y)} use:a={ev(y === 0 ? 0 : 'one')}`,
	vars: { x: '1', y: '1' },
	consts: { a: act('a'), b: act('b'), c: act('c'), o: `{tag: 'o'}` },
	legacy,
	ops: [{ x: '4' }, { x: '7' }, { x: '8' }, { x: '10' }, { y: `'1'` }, { y: '2' }, { y: 'null' }, { y: 'undefined' }, { y: '0' }, { x: '11', y: '0' }, { x: '14', y: 'false' }, 'hide']
});
tests.push({
	name: 'update',
	spec: ['use.update.comparison', 'use.multiple'],
	description: 'Which re-evaluations of a parameter expression call update: the first one always, objects and functions always, and other values when they are not the value of the last call',
	cases: [
		comparison(false),
		comparison(true),
		{
			title: 'functions and objects',
			use: `use:a={ev(x ? f : 1)} use:b={ev(x ? o : null)} use:c={ev(y)}`,
			vars: { x: '1', y: `{tag: 'y1'}` },
			consts: { a: act('a'), b: act('b'), c: act('c'), f: plain('f'), o: `{tag: 'o'}` },
			ops: [{ x: '2' }, { x: '3' }, { x: '0' }, { x: 'false' }, { x: '1', y: `{tag: 'y2'}` }, { y: `{tag: 'y2'}` }]
		},
		...[false, true].map((boundary) => ({
			title: `update throws${boundary ? ', in a boundary' : ''}`,
			use: `use:a={ev(x)} use:b={ev(x % 5)}`,
			vars: { x: '1' },
			consts: { a: act('a'), b: `{fn: 'b', ret: {tag: 'b', update: {fn: 'update', throws: 'boom'}, destroy: {fn: 'destroy'}}}` },
			boundary,
			ops: [{ x: '2' }, { x: '7' }, { x: '8' }, 'hide']
		})),
		...[false, true].map((boundary) => ({
			title: `an update that is truthy and not callable${boundary ? ', in a boundary' : ''}`,
			use: `use:a={ev(x)} use:b={ev(x)}`,
			vars: { x: '1' },
			consts: { a: act('a'), b: `{fn: 'b', ret: {tag: 'b', update: 'text', destroy: {fn: 'destroy'}}}` },
			boundary,
			ops: [{ x: '2' }, 'hide']
		}))
	]
});

tests.push({
	name: 'multiple',
	spec: ['use.multiple', 'use.modifiers', 'use.update.absent'],
	description: 'Several directives with the same name, and modifiers, which are ignored',
	cases: [
		{
			title: 'the same name',
			use: `use:a={ev(x)} use:a={ev(y)} use:a use:a={ev(x)} use:o.m={ev(y)} use:o.m`,
			vars: { x: '1', y: '1' },
			consts: { a: act('a'), o: `{tag: 'o', m: ${act('m')}}` },
			ops: [{ x: '2' }, { y: '2' }, { x: '3', y: '3' }, 'hide']
		},
		{
			title: 'modifiers',
			use: `use:a|b={ev(x)} use:o.m|a|once|o.m={ev(x)} use:a| use:a|global|local use:n?.b|a`,
			vars: { x: '1' },
			consts: { a: act('a'), o: `{tag: 'o', m: ${act('m')}}`, n: 'null' },
			ops: [{ x: '2' }, 'hide']
		}
	]
});

const destroyThrows = (/** @type {boolean} */ boundary, /** @type {string} */ op) => ({
	title: `destroy throws, ${op}${boundary ? ', in a boundary' : ''}`,
	use: `use:a use:b use:c`,
	consts: { a: act('a'), b: `{fn: 'b', ret: {tag: 'b', destroy: {fn: 'destroy', throws: 'boom'}}}`, c: act('c') },
	boundary,
	ops: [op]
});
tests.push({
	name: 'destroy',
	spec: ['use.destroy'],
	description: 'destroy is called once, as a method, without arguments, after the outros have finished and the element has been removed; exceptions of destroy',
	cases: [
		{
			title: 'outros',
			use: `use:a={ev(x)} use:b`,
			vars: { x: '1' },
			consts: { a: act('a'), b: act('b') },
			outros: 3,
			ops: [{ x: '2' }, 'hide', 'outroEnd', 'outroEnd', 'outroEnd', 'hide', 'unmount']
		},
		{
			title: 'an outro that is reversed',
			use: `use:a={ev(x)} use:b`,
			vars: { x: '1' },
			consts: { a: act('a'), b: act('b') },
			outros: 2,
			ops: ['hide', 'outroEnd', 'resume', { x: '2' }, 'hide', 'outroEnd', 'outroEnd']
		},
		{
			title: 'unmount, also while outros run',
			use: `use:a use:b`,
			consts: { a: act('a'), b: act('b') },
			outros: 1,
			ops: ['hide', 'unmount']
		},
		{ ...destroyThrows(false, 'hide') },
		{ ...destroyThrows(true, 'hide') },
		{ ...destroyThrows(false, 'unmount') },
		{ ...destroyThrows(true, 'unmount') },
		...[false, true].map((boundary) => ({
			title: `a destroy that is truthy and not callable${boundary ? ', in a boundary' : ''}`,
			use: `use:a use:b use:c`,
			consts: { a: act('a'), b: `{fn: 'b', ret: {tag: 'b', destroy: 1}}`, c: act('c') },
			boundary,
			ops: ['hide']
		}))
	]
});

// ---- the sources -------------------------------------------------------------------------------
/** @param {Case} c */
function sourceOf(c) {
	const script = [
		`import { build, ev, handled${c.outros ? ', out' : ''} } from './lib.js';`,
		...Object.entries(c.consts).map(([n, v]) => `const ${n} = build(${v});`),
		...Object.entries(c.vars ?? {}).map(([n, v]) => (c.legacy ? `let ${n} = build(${v});` : `let ${n} = $state.raw(build(${v}));`)),
		c.legacy ? 'let shown = true;' : 'let shown = $state(true);',
		'const ops = [',
		...c.ops.map((o) =>
			typeof o === 'string'
				? `\t() => { ${o === 'hide' ? 'shown = false; ' : o === 'resume' ? 'shown = true; ' : ''}},`
				: `\t() => { ${Object.entries(o).map(([n, v]) => `${n} = build(${v});`).join(' ')} },`
		),
		'];',
		'export function op(k) {',
		'\tops[k]();',
		'}'
	];
	const n = c.outros ?? 0;
	const inner = Array.from({ length: Math.max(0, n - 1) }, (_, i) => `<i out:out={${100 * (i + 1)}}></i>`).join('');
	const element = `{#if shown}<p ${c.use}${n ? ` out:out={${100 * n}}` : ''}>${inner}</p>{/if}`;
	const body = c.boundary ? `<svelte:boundary onerror={handled}>\n\t${element}\n\t{#snippet failed()}failed{/snippet}\n</svelte:boundary>` : element;
	return `<svelte:options runes={${!c.legacy}} />\n<script>\n${script.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${body}\n`;
}

const LIB = `// Generated by tools/lean-packages/14-element-directives-05.js. Do not edit: regenerate.
/** What happened since the last step. @type {string[]} */
let lines = [];
/** The exceptions that the error boundary handled. @type {string[]} */
let errors = [];
/** The host element, once an action has been called with it. @type {any} */
let host;

/** A value as it is shown: an element, a function by its label, an object by its tag. @param {any} v @returns {string} */
const show = (v) =>
	v instanceof Element
		? \`<\${v.localName}>\`
		: typeof v === 'function'
			? v.label
			: Array.isArray(v)
				? '[]'
				: v && typeof v === 'object'
					? \`{\${v.tag ?? ''}}\`
					: String(v);

/** An exception as it is shown. @param {any} e */
export const show_error = (e) => (e instanceof TypeError ? 'TypeError' : e.message);

/** The value that a description describes: \`{fn, ret}\` and \`{fn, throws}\` are functions. @param {any} v @returns {any} */
export function build(v) {
	if (v === null || typeof v !== 'object') return v;
	const { fn, ret, throws, ...rest } = v;
	const result = build(ret);
	const target =
		fn === undefined
			? {}
			: function (/** @type {any[]} */ ...args) {
					if (args[0] instanceof Element) host = args[0];
					lines.push(\`\${this?.tag ? \`\${this.tag}.\` : ''}\${fn}(\${args.map(show).join(', ')})\${host.isConnected ? '' : ' [out]'}\`);
					if (throws !== undefined) throw new Error(throws);
					return result;
				};
	if (fn !== undefined) Object.assign(target, { label: fn });
	for (const [k, x] of Object.entries(rest)) target[k] = build(x);
	return target;
}

/** Shows the value of a parameter expression. @template T @param {T} v @returns {T} */
export function ev(v) {
	lines.push(\`eval \${show(v)}\`);
	return v;
}

/** The \`onerror\` property of the boundary. @param {any} e */
export function handled(e) {
	errors.push(show_error(e));
}

/** A transition. @param {Element} _ @param {number} duration */
export const out = (_, duration) => ({ duration, tick() {} });

export function reset() {
	[lines, errors, host] = [[], [], undefined];
}
export function take() {
	const result = lines;
	lines = [];
	return result;
}
export const get_errors = () => errors;
`;

// ---- the expected values -----------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const all = tests.flatMap((t) => t.cases.map((c, i) => ({ t, c, file: `C${i}.svelte`, text: sourceOf(c) })));
const parsed = await runAst(
	all.map(({ text, c }) => astItem(text, { fragments: convert(text, { runes: !c.legacy }).syntax.fragments })),
	{ command: { cmd: BIN, args: ['ast'], cwd: ROOT } }
);
const input = all.map(({ t, c }, k) => {
	if (!parsed[k].ok) throw new Error(`${t.name}, ${c.title}: the model rejects the source text: ${JSON.stringify(parsed[k].error)}`);
	return {
		component: parsed[k].component,
		vars: Object.entries({ ...c.consts, ...c.vars }),
		ops: c.ops.map((o) => (typeof o !== 'string' ? { set: Object.entries(o) } : o === 'hide' ? { hide: c.outros ?? 0 } : { do: o }))
	};
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['apply-action'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

for (const t of tests) {
	const cases = all.map((x, k) => ({ ...x, out: outs[k] })).filter((x) => x.t === t);
	const table = cases.map(({ c, out }) => {
		if (out.error) throw new Error(`${t.name}, ${c.title}: ${out.error}`);
		const row = (/** @type {any} */ s, /** @type {number} */ i) => {
			const o = i ? c.ops[i - 1] : 'mount';
			const name = typeof o === 'string' ? o : Object.entries(o).map(([n, v]) => `${n} = ${v}`).join(', ');
			return `\t\t\t[${JSON.stringify(name)}, ${JSON.stringify(s.lines)}, ${JSON.stringify(s.throws)}, ${s.inDocument}]`;
		};
		return `\t{\n\t\ttitle: ${JSON.stringify(c.title)},\n\t\tsteps: [\n${out.steps.map(row).join(',\n')}\n\t\t],\n\t\thandled: ${JSON.stringify(out.handled)}\n\t}`;
	});
	for (const x of cases) files.set(`${t.name}/${x.file}`, x.text);
	files.set(`${t.name}/lib.js`, LIB);
	files.set(
		`${t.name}/main.svelte.js`,
		`// Generated by tools/lean-packages/14-element-directives-05.js. Do not edit: regenerate.\n${cases.map((x, i) => `import C${i} from './${x.file}';`).join('\n')}\n\nexport const components = [${cases.map((_, i) => `C${i}`).join(', ')}];\nexport { mount, unmount } from 'svelte';\nexport * from './lib.js';\n`
	);
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/14-element-directives-05.js from the Lean model
// (formal/lean/SvelteRender, Annex D, \`apply-action\`). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * For each component: the mount and the operations, each with what it evaluates and calls (\`[out]\`: the
 * element is not in the document), the exception that it throws, and whether the element is in the
 * document after it; and the exceptions that the error boundary handles.
 * @type {Array<{ title: string, steps: Array<[string, string[], string | null, boolean]>, handled: string[] }>}
 */
const cases = [
${table.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	async test({ module: m, assert, raf, flushSync }) {
		for (const [i, { title, steps, handled }] of cases.entries()) {
			m.reset();
			const target = document.body.appendChild(document.createElement('section'));
			/** @type {any} */
			let instance;
			for (const [k, [name, lines, error, present]] of steps.entries()) {
				let thrown = null;
				try {
					if (k === 0) instance = m.mount(m.components[i], { target });
					else if (name === 'unmount') await m.unmount(instance);
					else if (name === 'outroEnd') raf.tick(raf.time + 100);
					else instance.op(k - 1);
					flushSync();
				} catch (e) {
					thrown = m.show_error(e);
				}
				const step = \`\${title}, step \${k}: \${name}\`;
				assert.deepEqual(m.take(), lines, step);
				assert.equal(thrown, error, \`exception of \${step}\`);
				assert.equal(target.querySelector('p') !== null, present, \`element after \${step}\`);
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
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${tests.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: ${tests.length} tests`);
}
