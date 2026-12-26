#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-07) for ApplyAttachment
 * (spec/14-element-directives/02-attach-tag.md, sec-applyattachment) from the Lean model.
 *
 * A test has several cases. A case is a component in runes mode or legacy mode with one element, in an
 * `{#if}` block and optionally in an error boundary, that has attach tags; it is mounted, and then
 * operations assign variables, remove the element, or unmount the component. What is compared after each
 * step is what `svelte-model apply-attachment` computes (formal/lean/SvelteRender/
 * Pkg14ElementDirectives07*.lean: `runWrites`, the function that the theorems are about): the evaluations
 * of the attachment expressions, the calls of the attachments with the element as it is in the document at
 * that time, the calls of the returned functions with their this value and whether the element is still in
 * the document, the exception that the step throws, whether the element is in the document after it, and at
 * the end the exceptions that the boundary handled. The abstract syntax of the inputs is what the model
 * constructs from its own parse of the source text (`svelte-model ast`).
 *
 * No case has an attachment that throws when its effect runs again after a run that returned a function
 * (sec-annex-f-teardown-repeated), nor two exceptions of the content of one boundary (the reference does
 * not pass the second one to the boundary whose content is destroyed).
 *
 *   node tools/lean-packages/14-element-directives-07.js [--check]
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
const NAME = '90-formal-pkg-14-element-directives-07';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');

/**
 * `tags`: the attach tags and attributes of the element, and `content` its content. `vars`: the variables
 * of the script that change, and `consts` those that do not, each an expression of JavaScript and of the
 * tiny language of the model, in which a function is `{fn: 'label', ret: value}` or `{fn: 'label', throws:
 * 'message'}`, and `reads: ['x']` names the variables that it reads. Values with the same content are the
 * same value. A variable of a component in legacy mode is reactive only if the template refers to it, so
 * each one does (sec-legacy-state-classification). `ops`: the operations: an object of new values of variables, `hide` or `unmount`. `inferred`:
 * the component has no `runes` option.
 * @typedef {{ title: string, tags: string, content?: string, vars?: Record<string, string>, consts?: Record<string, string>, ops: Array<string | Record<string, string>>, boundary?: boolean, legacy?: boolean, inferred?: boolean }} Case
 */
/** @type {Array<{ name: string, spec: string[], description: string, cases: Case[] }>} */
const tests = [];

/** An attachment that returns a function. @param {string} l @param {string} [extra] */
const att = (l, extra = '') => `{fn: '${l}', ret: {fn: 'undo ${l}'}${extra}}`;
/** An attachment that returns nothing. @param {string} l */
const plain = (l) => `{fn: '${l}'}`;
/** The case in runes mode and in legacy mode. @param {Case} c @returns {Case[]} */
const modes = (c) => [c, { ...c, title: `${c.title}, in legacy mode`, legacy: true }];
/** The case without and with an error boundary. @param {Case} c @returns {Case[]} */
const bounds = (c) => [c, { ...c, title: `${c.title}, in a boundary`, boundary: true }];

tests.push({
	name: 'call',
	spec: ['attach.call', 'attach.legacy'],
	description: 'The attachment is called with the element, which is in the document with its attributes, directives and content; exceptions of the expression and of the attachment',
	cases: [
		...modes({
			title: 'the element',
			tags: `{@attach ev(f)} data-n={n} class="b" class:c={n % 2} {@attach ev(g)} style:color={s}`,
			content: '<b>{n}</b> text {#if n % 2}odd{/if}',
			vars: { f: plain('f'), n: '1', s: `'red'` },
			consts: { g: att('g', `, reads: ['n']`) },
			ops: [{ n: '2', f: plain('h') }, { n: '4', s: `'blue'` }, 'hide']
		}),
		...bounds({
			title: 'the attachment throws',
			tags: `{@attach ev(a)} {@attach ev(b)} {@attach ev(c)}`,
			consts: { a: att('a'), b: `{fn: 'b', throws: 'boom'}`, c: att('c') },
			ops: ['hide']
		}),
		...bounds({
			title: 'the expression throws',
			tags: `{@attach ev(a)} {@attach ev(n.p)} {@attach ev(a)}`,
			consts: { a: att('a'), n: 'undefined' },
			ops: []
		})
	]
});

/** @param {string} op @param {Record<string, string>} vars @returns {Case} */
const undoThrows = (op, vars) => ({
	title: `the returned function throws, ${op}`,
	tags: `{@attach ev(a)} {@attach ev(b)} {@attach ev(c)}`,
	vars: { b: `{fn: 'b', ret: {fn: 'undo b', throws: 'boom'}}` },
	consts: { a: att('a'), c: att('c') },
	ops: Object.keys(vars).length ? [vars, 'hide'] : [op]
});
tests.push({
	name: 'cleanup',
	spec: ['attach.cleanup', 'attach.legacy'],
	description: 'The returned function is called before the attachment, or another one, is called again and after the element has been removed; exceptions of the returned function',
	cases: [
		...modes({
			title: 'another attachment and a new run',
			tags: `{@attach ev(f)} {@attach ev(g)} data-x={x}`,
			vars: { f: att('f'), x: '1' },
			consts: { g: att('g', `, reads: ['x']`) },
			ops: [{ f: att('h') }, { x: '2' }, { f: plain('i'), x: '3' }, { f: att('f') }, 'hide', 'unmount']
		}),
		{ title: 'unmount', tags: `{@attach ev(f)} {@attach ev(g)}`, consts: { f: att('f'), g: att('g') }, ops: ['unmount'] },
		...bounds(undoThrows('hide', {})),
		...bounds(undoThrows('unmount', {})),
		undoThrows('another attachment', { b: att('d') }),
		...bounds(undoThrows('no attachment', { b: 'null' }))
	]
});

// The reference calls the new attachment (sec-annex-f-attach-after-cleanup-throw).
tests.push({
	name: 'defect-cleanup-replaced',
	spec: ['attach.cleanup', 'attach.change'],
	description: 'When the returned function throws before another attachment is called, the boundary destroys the element, and the other attachment is not called',
	cases: bounds(undoThrows('another attachment', { b: att('d') })).slice(1)
});

const ignored = ['undefined', 'null', '0', '1', `'text'`, 'true', `{tag: 'object'}`, `{tag: 'destroy', destroy: {fn: 'destroy'}}`, `[{fn: 'item'}]`];
tests.push({
	name: 'return-ignored',
	spec: ['attach.return.ignored', 'attach.legacy'],
	description: 'Return values that are not functions are ignored',
	cases: modes({
		title: 'values that are not callable',
		tags: `data-x={x} ${ignored.map((_, i) => `{@attach ev(r.r${i})}`).join(' ')}`,
		vars: { x: '1' },
		consts: { r: `{${ignored.map((v, i) => `r${i}: {fn: 'r${i}', reads: ['x'], ret: ${v}}`).join(', ')}}` },
		ops: [{ x: '2' }, 'hide']
	})
});

tests.push({
	name: 'falsy',
	spec: ['attach.falsy', 'attach.to-falsy', 'attach.legacy'],
	description: 'Falsy values are ignored; when the value becomes falsy the returned function is called and nothing is attached',
	cases: [
		...modes({
			title: 'falsy values',
			tags: `{@attach ev(f)} {@attach ev(n && g)} {@attach ev(undefined)} {@attach ev(null)} {@attach ev(false)} {@attach ev(0)} {@attach ev('')}`,
			vars: { f: 'undefined', n: '0' },
			consts: { g: att('g') },
			ops: [{ f: 'null' }, { f: 'false' }, { f: '0' }, { f: `''` }, { f: 'undefined' }, 'hide']
		}),
		...modes({
			title: 'to a falsy value and back',
			tags: `{@attach ev(n && f)} {@attach ev(g)}`,
			vars: { n: '1', g: plain('g') },
			consts: { f: att('f') },
			ops: [{ n: '0' }, { n: `''` }, { n: '2' }, { n: 'null', g: 'undefined' }, 'hide']
		})
	]
});

tests.push({
	name: 'not-callable',
	spec: ['attach.not-callable', 'attach.legacy'],
	description: 'Truthy values that are not functions throw a TypeError in the flush that applies them',
	cases: [
		...['1', `'text'`, 'true', `{tag: 'object'}`, '[]'].flatMap((v, i) =>
			bounds({ title: `${v} at the mount`, tags: `{@attach ev(a)} {@attach ev(b)} {@attach ev(a)}`, consts: { a: att('a'), b: v }, legacy: i % 2 === 1, ops: ['hide'] })
		),
		...[false, true].flatMap((legacy) =>
			bounds({
				title: `a change to 1${legacy ? ', in legacy mode' : ''}`,
				tags: `{@attach ev(a)} {@attach ev(b)}`,
				vars: { b: att('b') },
				consts: { a: att('a') },
				legacy,
				ops: [{ b: '1' }, 'hide']
			})
		)
	]
});

tests.push({
	name: 'same',
	spec: ['attach.same', 'attach.legacy'],
	description: 'A new evaluation to the same function does nothing',
	cases: modes({
		title: 'the same function',
		tags: `{@attach ev(n % 2 ? f : g)} {@attach ev(o.m)} {@attach ev(h)}`,
		vars: { n: '1', o: `{tag: 'o', m: ${att('m')}}`, h: att('h') },
		consts: { f: att('f'), g: att('g') },
		ops: [{ n: '3' }, { n: '2' }, { n: '4' }, { o: `{tag: 'p', m: ${att('m')}}` }, { o: `{tag: 'p', m: ${att('m')}}`, h: att('h') }, { n: '6', o: `{tag: 'q', m: ${plain('q')}}` }, 'hide']
	})
});

tests.push({
	name: 'multiple',
	spec: ['attach.multiple', 'attach.legacy'],
	description: 'Attach tags of one element are independent, also with the same function; a component without runes is in legacy mode',
	cases: [
		...modes({
			title: 'the same function in several tags',
			tags: `{@attach ev(f)} {@attach ev(f)} {@attach ev(n ? f : g)} {@attach ev(g)}`,
			vars: { n: '1', f: att('f') },
			consts: { g: att('g') },
			ops: [{ n: '0' }, { n: '1' }, { f: att('h') }, { f: plain('i'), n: '0' }, 'hide']
		}),
		{
			title: 'without a runes option',
			tags: `{@attach ev(f)} {@attach ev(f)} data-n={n}`,
			vars: { n: '1', f: att('f', `, reads: ['n']`) },
			legacy: true,
			inferred: true,
			ops: [{ n: '2' }, { f: att('f', `, reads: ['n']`) }, { f: 'null' }, { f: att('g') }, 'hide']
		}
	]
});

// ---- the sources -------------------------------------------------------------------------------
/** @param {Case} c */
function sourceOf(c) {
	const names = Object.keys({ ...c.consts, ...c.vars });
	const script = [
		`import { build, ev, handled } from './lib.js';`,
		`const read = { ${Object.keys(c.vars ?? {}).map((n) => `${n}: () => ${n}`).join(', ')} };`,
		...names.map((n) => {
			const constant = c.consts?.[n];
			const v = `build(${constant ?? c.vars?.[n]}, read)`;
			return constant !== undefined ? `const ${n} = ${v};` : c.legacy ? `let ${n} = ${v};` : `let ${n} = $state.raw(${v});`;
		}),
		c.legacy ? 'let shown = true;' : 'let shown = $state(true);',
		'const ops = [',
		...c.ops.map((o) =>
			typeof o === 'string'
				? `\t() => { ${o === 'hide' ? 'shown = false; ' : ''}},`
				: `\t() => { ${Object.entries(o).map(([n, v]) => `${n} = build(${v}, read);`).join(' ')} },`
		),
		'];',
		'export function op(k) {',
		'\tops[k]();',
		'}'
	];
	const element = `{#if shown}<p ${c.tags}>${c.content ?? ''}</p>{/if}`;
	const body = c.boundary ? `<svelte:boundary onerror={handled}>\n\t${element}\n\t{#snippet failed()}failed{/snippet}\n</svelte:boundary>` : element;
	return `${c.inferred ? '' : `<svelte:options runes={${!c.legacy}} />\n`}<script>\n${script.map((l) => `\t${l}`).join('\n')}\n</script>\n\n${body}\n`;
}

const LIB = `// Generated by tools/lean-packages/14-element-directives-07.js. Do not edit: regenerate.
/** What happened since the last step. @type {string[]} */
let lines = [];
/** The exceptions that the error boundary handled. @type {string[]} */
let errors = [];
/** The values that have been built, by their descriptions. @type {Map<string, any>} */
let values = new Map();
/** The host element, once an attachment has been called with it. @type {any} */
let host;

/** The canonical DOM of a node, as the model writes it. @param {Node} node @returns {string} */
function canon(node) {
	if (node instanceof Text) return node.data;
	if (!(node instanceof Element)) return '';
	const attributes = new Map(Array.from(node.attributes, (a) => [a.name, a.value]));
	if (attributes.has('class')) attributes.set('class', Array.from(node.classList).sort().join(' '));
	const { style } = /** @type {HTMLElement} */ (node);
	if (attributes.has('style')) attributes.set('style', Array.from(style, (p) => \`\${p}:\${style.getPropertyValue(p)}\`).sort().join(';'));
	const start = [...attributes].sort(([a], [b]) => (a < b ? -1 : 1)).map(([n, v]) => \` \${n}="\${v}"\`);
	return \`<\${node.localName}\${start.join('')}>\${Array.from(node.childNodes, canon).join('')}</\${node.localName}>\`;
}

/** A value as it is shown: an element, a function by its label, an object by its tag. @param {any} v @returns {string} */
const show = (v) =>
	v instanceof Element
		? canon(v)
		: typeof v === 'function'
			? v.label
			: Array.isArray(v)
				? '[]'
				: v && typeof v === 'object'
					? \`{\${v.tag ?? ''}}\`
					: String(v);

/** An exception as it is shown. @param {any} e */
export const show_error = (e) => (e instanceof TypeError ? 'TypeError' : e.message);

/**
 * The value that a description describes: \`{fn, ret}\` and \`{fn, throws}\` are functions, which read the
 * variables \`reads\` of the component. Equal descriptions give the same value.
 * @param {any} v @param {Record<string, () => unknown>} read @returns {any}
 */
export function build(v, read) {
	if (v === null || typeof v !== 'object') return v;
	const key = JSON.stringify(v);
	if (!values.has(key)) values.set(key, create(v, read));
	return values.get(key);
}

/** @param {any} v @param {Record<string, () => unknown>} read */
function create(v, read) {
	if (Array.isArray(v)) return v.map((x) => build(x, read));
	const { fn, ret, throws, reads = [], ...rest } = v;
	if (fn === undefined) return Object.fromEntries(Object.entries(rest).map(([k, x]) => [k, build(x, read)]));
	const result = build(ret, read);
	return Object.assign(
		function (/** @type {any[]} */ ...args) {
			if (args[0] instanceof Element) host = args[0];
			lines.push(\`\${this === undefined ? '' : \`\${show(this)}.\`}\${fn}(\${args.map(show).join(', ')})\${host.isConnected ? '' : ' [out]'}\`);
			for (const n of reads) read[n]();
			if (throws !== undefined) throw new Error(throws);
			return result;
		},
		{ label: fn }
	);
}

/** Shows the value of an attachment expression. @template T @param {T} v @returns {T} */
export function ev(v) {
	lines.push(\`eval \${show(v)}\`);
	return v;
}

/** The \`onerror\` property of the boundary. @param {any} e */
export function handled(e) {
	errors.push(show_error(e));
}

export function reset() {
	[lines, errors, values, host] = [[], [], new Map(), undefined];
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
		legacy: c.legacy ?? false,
		ops: c.ops.map((o) => (typeof o === 'string' ? { do: o } : { set: Object.entries(o) }))
	};
});
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['apply-attachment'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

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
		`// Generated by tools/lean-packages/14-element-directives-07.js. Do not edit: regenerate.\n${cases.map((x, i) => `import C${i} from './${x.file}';`).join('\n')}\n\nexport const components = [${cases.map((_, i) => `C${i}`).join(', ')}];\nexport { mount, unmount } from 'svelte';\nexport * from './lib.js';\n`
	);
	const throws = cases.some(({ out }) => out.steps.some((/** @type {any} */ s) => s.throws !== null));
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/14-element-directives-07.js from the Lean model
// (formal/lean/SvelteRender, Annex D, \`apply-attachment\`). Do not edit: regenerate.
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
${throws ? "\tisolate: true, // an exception leaves the flush of svelte 5.59.2, which leaves its batch behind and runs it in later tests\n" : ''}	modes: ['client'],
	async test({ module: m, assert, flushSync }) {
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
