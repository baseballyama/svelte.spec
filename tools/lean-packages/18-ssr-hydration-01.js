#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-18-ssr-hydration-01) for the options and the
 * result of `render` and for the `csp` option with `hydratable`, from the Lean model of the package
 * 18-ssr-hydration-01 (Annex D.7). Each test renders one component several times; the command
 * `render-api` (SvelteSSR/Pkg18SsrHydration01Command.lean) gives what each call of `render`, each
 * read of `head`, `body` and `html`, and each await gives.
 *
 * Each instance of a root component shows the number of instances created before it, so reads that
 * rendered again would give other strings. When a result is both read and awaited, the number of
 * renders is implementation-defined, and the component does not show it.
 *
 * The requirements that a test names are those that its expected values exercise (`exercised`).
 *
 *   node tools/lean-packages/18-ssr-hydration-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-18-ssr-hydration-01');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** The runtime errors that the tests expect; any other code is a failure of the model to evaluate. */
const CODES = ['invalid_id_prefix', 'invalid_csp', 'await_invalid', 'server_context_required', 'html_deprecated'];

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/**
 * @typedef {{ props?: [string, string][] | 'undefined', idPrefix?: string, csp?: { nonce?: string, hash?: string } }} Options JavaScript expressions
 * @typedef {{ options: Options | null, ops: string[] }} Session
 */

/**
 * A component as the model reads it: its fragment after CleanFragmentNodes (sec-cleanfragmentnodes),
 * which puts `svelte:head` before the other nodes (sec-svelte-head-order).
 * @param {any} c
 */
const cleaned = (c) => {
	const head = (/** @type {any} */ n) => n.el === 'svelte:head';
	return { ...c, body: [...c.body.filter(head), ...c.body.filter((/** @type {any} */ n) => !head(n))] };
};

/** @param {any} app @param {boolean} async @param {Session} s */
function model(app, async, s) {
	const props = app.props.map((/** @type {any[]} */ [key, dflt, name = key]) => [key, dflt, name]);
	const options = s.options?.props === 'undefined' ? { ...s.options, props: null } : s.options ?? {};
	const input = JSON.stringify({ async, runs: 0, app: { ...cleaned(app), props, components: app.components.map(cleaned) }, options, ops: s.ops });
	const out = JSON.parse(execFileSync(BIN, ['render-api'], { input, encoding: 'utf8' }));
	if (typeof out.error === 'string') throw new Error(`render-api: ${out.error}\n${input}`);
	/** @param {any} e */
	const code = (e) => {
		if (!CODES.includes(e?.code)) throw new Error(`render-api: ${JSON.stringify(e)}\n${input}`);
		return { error: e.code };
	};
	/** @param {any} v */
	const string = (v) => ('error' in v ? code(v.error) : markup(v.value));
	if (out.threw) return code(out.threw);
	return out.outs.map((/** @type {any} */ o) => {
		// whether `then` throws or calls its second function when the render fails is not checked
		if (!('body' in o)) return string(o);
		if (o.via && o.via !== 'fulfilled') throw new Error(`render-api: ${o.via}\n${input}`);
		const attrs = o.first && Object.fromEntries(o.first.attrs);
		// the hash of the model is that of its own script; a test computes that of the actual script
		const hashes = o.hashes.map((/** @type {string} */ h) => {
			if (h !== 'sha256-' + createHash('sha256').update(o.first.text, 'utf8').digest('base64')) throw new Error(`wrong hash ${h}`);
			return 'hash of the script';
		});
		return { head: markup(o.head), body: markup(o.body), html: string(o.html), script: attrs, hashes };
	});
}

/** HTML without comments. @param {string} s */
const markup = (s) => s.replace(/<!--.*?-->/gs, '');

/* ---------- components ---------- */

/** The number of instances of the root component, this one included, since a test set it to 0. */
const COUNT = '(globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1)';

/** @param {any} n @returns {string} */
function source(n) {
	const all = (/** @type {any[]} */ ns) => ns.map(source).join('');
	const attrs = (/** @type {[string, string][]} */ as) => as.map(([k, e]) => ` ${k}={${e}}`).join('');
	if (n.text) return n.text.map((/** @type {any} */ p) => (typeof p === 'string' ? p : `{${p.js}}`)).join('');
	if (n.el === 'meta') return `<meta${attrs(n.attrs)}>`;
	if (n.el) return `<${n.el}${attrs(n.attrs ?? [])}>${all(n.kids ?? [])}</${n.el}>`;
	if (n.if) return `{#if ${n.if}}${all(n.then)}${n.else.length ? `{:else}${all(n.else)}` : ''}{/if}`;
	if (n.each) return `{#each ${n.each} as ${n.as}}${all(n.body)}{/each}`;
	if (n.raw) return `{@html ${n.raw}}`;
	return `<${n.comp}${attrs(n.props)} />`;
}

/** @param {any} c @param {string[]} script its first statements */
function component(c, script) {
	const props = c.props.map((/** @type {[string, string | null, string?]} */ [k, e, name = k]) => (name === k ? k : `${k}: ${name}`) + (e === null ? '' : ` = ${e}`)).concat(c.rest ? [`...${c.rest}`] : []);
	const lines = script.concat(props.length ? [`let { ${props.join(', ')} } = $props();`] : [],
		(c.script ?? []).map((/** @type {any} */ s) => (s.const ? `const ${s.const} = ${s.value};` : `const ${s.hydratable} = hydratable(${JSON.stringify(s.key)}, () => ${s.value.startsWith('{') ? `(${s.value})` : s.value});`)));
	return `<script>\n${lines.map((l) => `\t${l.replaceAll('</', '<\\/')}\n`).join('')}</script>\n\n${c.body.map(source).join('')}\n`;
}

/** The options as JavaScript. @param {Options | null} o */
function optionsJs(o) {
	if (!o) return 'undefined';
	const members = [];
	if (o.props === 'undefined') members.push('props: undefined');
	else if (o.props) members.push(`props: { ${o.props.map(([k, e]) => `${k}: ${e}`).join(', ')} }`.replace('{  }', '{}'));
	if (o.idPrefix !== undefined) members.push(`idPrefix: ${o.idPrefix}`);
	if (o.csp) members.push(`csp: { ${Object.entries(o.csp).map(([k, e]) => `${k}: ${e}`).join(', ')} }`.replace('{  }', '{}'));
	return members.length ? `{ ${members.join(', ')} }` : '{}';
}

/**
 * The requirements that the expected values of the sessions of a component exercise.
 * @param {any} app @param {boolean} async @param {Session[]} sessions @param {any[]} outs
 */
function exercised(app, async, sessions, outs) {
	/** @type {Set<string>} */
	const ids = new Set();
	const awaits = app.script.some((/** @type {any} */ s) => s.value.startsWith('await '));
	const hydratable = app.script.some((/** @type {any} */ s) => s.hydratable);
	const works = awaits || hydratable || JSON.stringify(app).includes('"await ');
	sessions.forEach(({ options, ops }, i) => {
		const out = outs[i];
		if (!Array.isArray(out)) return ids.add('api.render.csp-invalid');
		const all = ops.map((op, j) => ({ op, out: out[j], ok: !out[j].error }));
		const awaited = all.filter((o) => (o.op === 'await' || o.op === 'then') && o.ok);
		const read = (/** @type {string} */ op) => all.some((o) => o.op === op && o.ok);
		if (all.some((o) => o.out.error === 'invalid_id_prefix')) ids.add('api.render.id-prefix-invalid');
		if (all.some((o) => o.out.error === 'await_invalid')) ids.add('async.ssr.sync-invalid');
		if (!all.some((o) => o.ok)) return;
		if (Array.isArray(options?.props) && options.props.length) ids.add('api.render.props');
		else if (options?.props === undefined || options.props === 'undefined') ids.add('api.render.props-default');
		if (read('head') || read('body')) ids.add('api.render.result');
		if (read('html') && read('body')) ids.add('api.render.html-alias');
		if (awaits && (read('head') || read('body') || read('html'))) ids.add('async.ssr.sync-independent-step');
		if (!awaited.length) return;
		ids.add('api.render.thenable').add(async ? 'api.render.html-deprecated' : 'api.render.html-alias');
		if (!works && (read('head') || read('body'))) ids.add('api.render.sync-mode-await');
		for (const { out } of awaited) {
			if (!out.script) continue;
			const nonce = options?.csp?.nonce;
			if (out.script.nonce) ids.add('api.hydratable.csp.nonce');
			if (nonce === "''") ids.add('api.hydratable.csp.nonce-empty');
			if (out.hashes.length) ids.add('api.hydratable.csp.hash');
			if (!options?.csp) ids.add('api.hydratable.csp.none');
		}
	});
	return ids;
}

/**
 * @param {string} name @param {string[] | null} spec null: every requirement that is exercised @param {string} description
 * @param {any} app @param {boolean} async @param {Session[]} sessions
 */
function test(name, spec, description, app, async, sessions) {
	const hyd = app.script.some((/** @type {any} */ s) => s.hydratable);
	// first, because a synchronous render that fails at an `await` leaves the rest of the script to run later
	const head = [...(hyd ? [`import { hydratable } from 'svelte';`] : []), ...app.components.map((/** @type {any} */ c) => `import ${c.name} from './${c.name}.svelte';`), `const runs = ${COUNT};`];
	files.set(`${name}/App.svelte`, component(app, head));
	for (const c of app.components) files.set(`${name}/${c.name}.svelte`, component(c, []));
	files.set(`${name}/main.svelte.js`, `import { render } from 'svelte/server';\nimport App from './App.svelte';\n\nexport const run = (options) => (options === undefined ? render(App) : render(App, options));\n`);
	const outs = sessions.map((s) => model(app, async, s));
	const ids = exercised(app, async, sessions, outs);
	for (const id of spec ?? []) if (!ids.has(id)) throw new Error(`${name} does not exercise ${id}`);
	const list = sessions.map((s, i) => {
		const out = outs[i];
		const lines = Array.isArray(out)
			? `[\n${s.ops.map((op, j) => `\t\t\t['${op}', ${JSON.stringify(out[j])}]`).join(',\n')}\n\t\t]` : JSON.stringify(out);
		return `\t\t[${optionsJs(s.options)}, ${lines}]`;
	});
	const options = [
		`\tspec: ${JSON.stringify(spec ?? [...ids].sort()).replace(/"/g, "'").replace(/,/g, ', ')}`,
		`\tdescription: ${JSON.stringify(description)}`,
		`\tkind: 'runtime'`,
		`\tmodes: ['server']`,
		...(async ? [`\tcompileOptions: { experimental: { async: true } }`] : []),
		`\ttestServer: (ctx) => runSessions(ctx, [\n${list.join(',\n')}\n\t])`
	];
	files.set(`${name}/test.js`, `import { defineTest } from '#harness';\nimport { runSessions } from '../_lib/run.js';\n\nexport default defineTest({\n${options.join(',\n')}\n});\n`);
}

files.set('_lib/run.js', `// Generated by tools/lean-packages/18-ssr-hydration-01.js. Do not edit.
import { createHash } from 'node:crypto';

/** HTML as a DOM without comments, with the script element if there is one taken out. */
function parse(html) {
	const t = document.createElement('template');
	t.innerHTML = html;
	const walk = (node) => {
		for (const child of [...node.childNodes]) {
			if (child.nodeType === 8) child.remove();
			else walk(child);
		}
		if (node.attributes) {
			const attrs = [...node.attributes].map((a) => [a.name, a.value]).sort(([a], [b]) => (a < b ? -1 : 1));
			for (const [k] of attrs) node.removeAttribute(k);
			for (const [k, v] of attrs) node.setAttribute(k, v);
		}
	};
	walk(t.content);
	t.content.normalize();
	const script = t.content.querySelector('script');
	script?.remove();
	// white space around the script element is not specified, and the generated markup has none at its ends
	return { script, html: t.innerHTML.trim() };
}

const same = (html) => parse(html).html;

/** @param {any} ctx @param {[any, any][]} sessions the options, and what each operation gives */
export async function runSessions({ module, assert, level }, sessions) {
	/** Check that a call throws an error with a code. */
	const fails = async (f, code, message) => {
		let error;
		try {
			await f();
		} catch (e) {
			error = e;
		}
		assert.ok(error, message + ': throws ' + code);
		if (level !== 'language') assert.equal(/svelte\\.dev\\/e\\/(\\w+)/.exec(error.message)?.[1], code, message);
	};
	const equal = (actual, expected, message) => {
		assert.equal(typeof actual, 'string', message);
		assert.equal(same(actual), same(expected), message);
	};

	for (const [i, [options, outs]] of sessions.entries()) {
		const name = 'render ' + i;
		globalThis.__pkg18_01_runs = 0;
		if (!Array.isArray(outs)) {
			await fails(() => module.run(options), outs.error, name);
			continue;
		}
		let result;
		try {
			result = module.run(options);
		} catch (e) {
			// invalid_id_prefix may be thrown by the call
			if (outs.some(([, o]) => o.error !== 'invalid_id_prefix')) throw e;
			await fails(() => { throw e; }, 'invalid_id_prefix', name);
			continue;
		}
		/** the strings that the reads gave */
		const read = {};
		for (const [j, [op, out]] of outs.entries()) {
			const message = name + ', ' + op + ' ' + j;
			if (op !== 'await' && op !== 'then') {
				if (out.error) {
					await fails(() => result[op], out.error, message);
					continue;
				}
				const value = result[op];
				equal(value, out, message);
				read[op] ??= value;
				assert.equal(value, read[op], message + ': the same string again');
				if (read.html !== undefined && read.body !== undefined) assert.equal(read.html, read.body, message + ': html is body');
				continue;
			}
			assert.equal(typeof result.then, 'function', message);
			let settled = () => result;
			if (op === 'then') {
				// a call of the method with two functions; when the render fails, it calls the second or throws
				const calls = [];
				settled = async () => {
					await result.then((object) => void calls.push({ object }), (error) => void calls.push({ error }));
					assert.equal(calls.length, 1, message + ': one call');
					if ('error' in calls[0]) throw calls[0].error;
					return calls[0].object;
				};
			}
			if (out.error) {
				await fails(settled, out.error, message);
				continue;
			}
			const object = await settled();
			const { script, html } = parse(object.head);
			assert.equal(html, same(out.head), message + ': head');
			equal(object.body, out.body, message + ': body');
			if (out.html.error) await fails(() => object.html, out.html.error, message + ': html');
			else assert.equal(object.html, object.body, message + ': html');
			assert.equal(script !== null, out.script !== null, message + ': script');
			if (out.script) assert.equal(script.getAttribute('nonce'), out.script.nonce ?? null, message + ': nonce');
			assert.ok(Array.isArray(object.hashes.script), message + ': hashes');
			const hashes = out.hashes.map(() => 'sha256-' + createHash('sha256').update(script.textContent, 'utf8').digest('base64'));
			assert.deepEqual([...object.hashes.script], hashes, message + ': hashes');
			// the same strings, except for the script element and the marks of an implementation
			for (const op of ['head', 'body']) {
				if (read[op] !== undefined) assert.equal(same(object[op]), same(read[op]), message + ': ' + op + ' is the one that was read');
			}
		}
	}
}
`);

/* ---------- the tests ---------- */

/** @param {string} s */
const js = (s) => ({ js: s });
/** @param {string} tag @param {any[]} kids */
const el = (tag, ...kids) => ({ el: tag, kids });
/** @param {any[]} parts */
const text = (...parts) => ({ text: parts });
/** @param {any[]} body @param {any} [more] */
const app = (body, more = {}) => ({ props: [], rest: null, script: [], components: [], ...more, body });
const runs = el('i', text(js('runs')));
/** @param {...string} ops @returns {(options: Options | null) => Session} */
const ops = (...ops) => (options) => ({ options, ops });

const child = { name: 'Child', props: [['v', "'fallback'"], ['w', null]], body: [el('b', text(js('v'), '/', js('w'))), { el: 'svelte:head', kids: [{ el: 'meta', attrs: [['name', 'v']] }] }] };
const shared = {
	props: [['a', "'A' + 1"], ['b', null], ['c', '[1, 2]']], rest: 'rest', components: [child],
	script: [{ const: 'd', value: "a + '!'" }]
};
const content = [
	el('p', text(js('a'), '|', js('b'), '|', js('d'))), { el: 'p', attrs: [['title', 'b'], ['id', 'rest.id']], kids: [text(js('rest.x'))] },
	{ each: 'c', as: 'x', body: [el('u', text(js('x')))] }, { if: 'rest.x', then: [{ comp: 'Child', props: [['v', 'a'], ['w', 'b']] }], else: [{ comp: 'Child', props: [['w', 'd']] }] },
	{ raw: "'<em>' + a + '</em>'" }, { el: 'svelte:head', kids: [{ el: 'meta', attrs: [['content', 'a']] }] }
];
const both = /** @type {[string, boolean][]} */ ([['', false], ['-async', true]]);
const mode = (/** @type {boolean} */ async) => (async ? 'async mode' : 'without async mode');

for (const [suffix, async] of both) {
	const main = app([...content, runs], shared);
	const names = app([el('p', text(js('x'), '|', js('b'), '|', js('y'), '|', js('rest.z'), '|', js('rest.a'))), runs],
		{ props: [['a', '1', 'x'], ['b', "x + '?'"], ['c', null, 'y']], rest: 'rest' });
	const pure = app(content, shared);
	/** @type {(Options | null)[]} */
	const given = [
		{ props: [['a', "'<x>&'"], ['b', "'B\"'"], ['c', '[3]'], ['x', '1'], ['id', "'i'"]] },
		{ props: [['b', "'only b'"]] }, { props: [['a', 'undefined'], ['b', '0'], ['x', "''"]] }, { props: [['a', 'null'], ['c', '[]']] }
	];
	/** @type {(Options | null)[]} */
	const absent = [null, {}, { props: [] }, { props: 'undefined' }, { idPrefix: "'p'" }, { csp: {} }];
	test(`props${suffix}`, ['api.render.props'], `The root instance receives the props option: declared props, fallback values and the rest object (${mode(async)})`,
		main, async, given.flatMap((o) => [ops('body', 'head')(o), ops('await')(o)]));
	test(`props-names${suffix}`, ['api.render.props', 'api.render.props-default'], `The root instance receives the props option by the names of its properties, and a fallback value can use the props before it (${mode(async)})`,
		names, async, [{ props: [['a', "'A'"], ['x', "'X'"], ['c', '2'], ['z', '3']] }, { props: [['x', "'X'"], ['b', "'B'"], ['y', "'Y'"]] }, { props: [['a', 'null'], ['b', 'undefined']] }, null]
			.flatMap((o) => [ops('body')(/** @type {any} */ (o)), ops('await')(/** @type {any} */ (o))]));
	test(`props-default${suffix}`, ['api.render.props-default'], `Without the props option every prop of the root takes its fallback value, as with an empty object (${mode(async)})`,
		main, async, absent.flatMap((o) => [ops('body', 'head')(o), ops('await')(o)]));
	test(`result-reads${suffix}`, ['api.render.result', 'api.render.html-alias'], `head, body and html of a render result give the strings of one render, in every order and any number of times (${mode(async)})`,
		main, async, [['head', 'body', 'html', 'head', 'body', 'html'], ['html', 'body', 'html'], ['body', 'head', 'body'], ['html', 'head', 'html', 'body']].map((l, i) => ops(...l)(given[i % 2])));
	test(`thenable${suffix}`, ['api.render.thenable', ...(async ? ['api.render.html-deprecated'] : ['api.render.html-alias'])],
		`Awaiting a render result gives an object with head, body and a list of hashes${async ? ', whose html property throws html_deprecated' : ', whose html property is its body'}; awaiting it again gives the same (${mode(async)})`,
		main, async, [ops('await')(given[0]), ops('then')(given[0]), ops('then', 'await', 'then')(null), ops('then')({ idPrefix: "'--'" }), ops('await')(null), ops('await', 'await')({ csp: { nonce: "'n'" } }), ops('await')({ csp: { hash: 'true' } })]);
	test(`sync-mode-await${suffix}`, ['api.render.sync-mode-await', 'api.render.thenable'], `Awaiting the render result of a component without asynchronous work gives the head and body that reading them gives (${mode(async)})`,
		pure, async, given.concat(absent).flatMap((o) => [ops('head', 'body', 'await')(o), ops('await', 'body', 'head')(o)]));
	test(`id-prefix-invalid${suffix}`, ['api.render.id-prefix-invalid'], `Rendering fails with invalid_id_prefix exactly when idPrefix contains two consecutive hyphens (${mode(async)})`,
		pure, async, ["'--'", "'a--'", "'--a'", "'a---b'", "'a-b--c'", "'é--'", "''", "'-'", "'a-'", "'-a-b-'", "'- -'", 'undefined'].flatMap((p) =>
			[ops('body')({ idPrefix: p }), ops('html', 'head')({ idPrefix: p }), ops('await')({ idPrefix: p })]));
	const values = ['undefined', "''", 'false', "'v'", 'true'];
	test(`csp-invalid${suffix}`, ['api.render.csp-invalid'], `render throws invalid_csp exactly when nonce and hash are both truthy (${mode(async)})`,
		pure, async, ['undefined', "''", "'n'"].flatMap((nonce) => values.concat('0', '1').map((hash) => ops('body')({ csp: { nonce, hash } })))
			.concat([ops('body')({ csp: { hash: 'true', nonce: "'n'" }, idPrefix: "'--'" }), ops('body')({ csp: { hash: 'true' } }), ops('body')({ csp: { nonce: "'n'" } })]));
}

// `await` expressions in the script: a synchronous read fails only when the template reads a constant
// that is declared by such a statement or a later one
const late = (/** @type {any[]} */ script, /** @type {string} */ read) => app([
	el('p', text(js('p'), '|', js('early'))),
	{ if: 'p', then: [el('b', text(js('q')))], else: [el('i', text(js(read)))] },
	{ each: "['c', 'd']", as: read, body: [el('u', text(js(read)))] }
], { props: [['p', null], ['q', "'Q'"]], script: [{ const: 'early', value: "q + '!'" }, ...script] });
const lateSessions = [{ props: [['p', '1']] }, { props: [['p', "'P'"], ['q', '2']] }, { props: [['q', '3']] }, null]
	.flatMap((o) => [ops('head', 'body', 'html', 'body'), ops('body', 'await'), ops('then', 'body')].map((f) => f(/** @type {any} */ (o))));
const lateIds = ['api.render.result', 'api.render.thenable', 'async.ssr.sync-independent-step', 'async.ssr.sync-invalid'];
test('sync-read-await', lateIds, 'Reading a render result gives the output when the template reads no constant of an await expression in the script, and fails with await_invalid otherwise',
	late([{ const: 'c', value: "await 'C'" }], 'c'), true, lateSessions);
test('sync-read-after-await', lateIds, 'Reading a render result fails with await_invalid when the template reads a constant declared after an await expression in the script, and only then',
	late([{ const: 'c', value: 'await 1' }, { const: 'd', value: "'D' + 1" }], 'd'), true, lateSessions);
test('sync-read-hydratable-after-await', [...lateIds, 'api.hydratable.csp.none'], 'A call of hydratable after an await expression in the script does not make a synchronous read fail, and its value is in the awaited head',
	late([{ const: 'c', value: 'await 1' }, { hydratable: 'd', key: 'k', value: "'D'" }], 'd'), true, lateSessions);

const values = [['number', '1 + 1'], ['text', "'</script><!--'"], ['object', "{ a: [1, null, undefined], b: 'é' }"]];
for (const [name, value] of values) {
	const show = name === 'object' ? 'h.b' : 'h';
	const hyd = app([el('p', text(js(show))), el('p', text(js('more'))), { el: 'svelte:head', kids: [{ el: 'meta', attrs: [['name', "'m'"]] }] }],
		{ script: [{ hydratable: 'h', key: `k-${name}</script>`, value }, { hydratable: 'more', key: 'more', value: "'second'" }] });
	/** @param {string} what @param {string} id @param {string} description @param {NonNullable<Options['csp']>[]} csps @param {(Options | null)[]} [others] */
	const csp = (what, id, description, csps, others = []) => test(`hydratable-csp-${what}-${name}`, [id], description, hyd, true,
		[...csps.map((c) => ({ csp: c })), ...others].map((o) => ops('await')(o)));
	csp('nonce', 'api.hydratable.csp.nonce', 'The script element of hydratable values has the nonce of the csp option',
		[{ nonce: "'abc123'" }, { nonce: "'r4nd+/=='" }, { nonce: "'abc'", hash: 'false' }, { nonce: "'x'", hash: "''" }]);
	csp('nonce-empty', 'api.hydratable.csp.nonce-empty', 'An empty nonce is as no nonce: no attribute, and a hash when hash is truthy',
		[{ nonce: "''" }, { nonce: "''", hash: 'false' }, { nonce: "''", hash: 'true' }]);
	csp('hash', 'api.hydratable.csp.hash', 'With a truthy hash, hashes.script has the SHA-256 hash of the text of the script element of hydratable values',
		[{ hash: 'true' }, { hash: '1' }, { nonce: 'undefined', hash: "'yes'" }]);
	csp('none', 'api.hydratable.csp.none', 'Without a nonce and a hash, the script element has no nonce attribute and hashes.script is empty',
		[{}, { hash: 'false' }, { nonce: 'undefined', hash: 'undefined' }], [null, {}]);
}

/** A deterministic pseudo-random generator. @param {number} seed */
function rng(seed) {
	let a = seed;
	const next = () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		/** @param {number} n */ int: (n) => Math.floor(next() * n),
		/** @template T @param {T[]} xs @returns {T} */ pick: (xs) => xs[Math.floor(next() * xs.length)],
		/** @param {number} p */ chance: (p) => next() < p
	};
}

for (let seed = 1; seed <= 32; seed++) {
	const r = rng(seed * 7919);
	const async = r.chance(0.7);
	const kind = async ? r.pick(['plain', 'await', 'hydratable']) : 'plain';
	const literal = () => r.pick(["'s'", "'<&'", '3', 'null', 'undefined', "''", 'true', '0']);
	const props = ['p', 'q', 'r'].slice(0, 1 + r.int(3)).map((k) => [k, r.chance(0.6) ? r.pick([literal(), '1 + 2']) : null]);
	const rest = r.chance(0.6) ? 'rest' : null;
	const names = props.map((p) => /** @type {string} */ (p[0])).concat(rest ? ['rest.x', 'rest.q'] : []);
	/** @type {any[]} */
	const script = [];
	/** @type {string[]} */
	const more = [];
	if (kind === 'await') {
		script.push({ const: 'c', value: `await (${r.pick(names)} ?? 'n')` });
		if (r.chance(0.5)) {
			script.push({ const: 'd', value: `${r.pick(names)} === ${literal()}` });
			more.push('d');
		}
	}
	else if (kind === 'hydratable') script.push({ hydratable: 'c', key: r.pick(['k', 'é"', '</script>']), value: `[${r.pick(names)}, ${literal()}]` });
	else script.push({ const: 'c', value: `${r.pick(names)} === ${literal()}` });
	const show = kind === 'hydratable' ? 'c.length' : 'c';
	names.push(show, ...more);
	let budget = 8;
	/** @param {string[]} vars @param {number} depth @returns {any[]} */
	const frag = (vars, depth) => {
		const e = () => r.pick(vars);
		// with `await` expressions in the template too; their order is not observable here
		const w = () => (kind === 'await' && r.chance(0.3) ? `await (${e()})` : e());
		const out = [el(r.pick(['p', 'b']), text(js(w()), '-', js(e())))];
		for (let n = r.int(3) + (depth ? 0 : 1); n > 0 && budget > 0; n--) {
			budget--;
			const k = r.int(depth > 2 ? 2 : 6);
			if (k === 0) out.push(/** @type {any} */ ({ el: 'span', attrs: [['title', r.pick(vars.filter((v) => v !== show && !more.includes(v)))]], kids: [text(js(e()))] }));
			else if (k === 1) out.push(/** @type {any} */ ({ raw: `'<em>' + (${e()} ? 1 : 2) + '</em>'` }));
			else if (k === 2) out.push(el('div', ...frag(vars, depth + 1)));
			else if (k === 3) out.push(/** @type {any} */ ({ if: w(), then: frag(vars, depth + 1), else: r.chance(0.5) ? frag(vars, depth + 1) : [] }));
			else if (k === 4) out.push(/** @type {any} */ ({ each: r.pick(["['x', 'y']", '[]', '[1, 2, 3]']), as: `i${depth}`, body: frag([...vars, `i${depth}`], depth + 1) }));
			else out.push(/** @type {any} */ ({ comp: 'Child', props: r.chance(0.5) ? [['v', e()]] : [['w', e()], ['v', e()]] }));
		}
		return out;
	};
	const body = frag(names, 0);
	if (r.chance(0.7)) body.push(/** @type {any} */ ({ el: 'svelte:head', kids: [{ el: 'meta', attrs: [['name', r.pick(names.filter((v) => v !== show && !more.includes(v)))]] }] }));
	const components = JSON.stringify(body).includes('"Child"') ? [child] : [];
	const root = app(body, { props, rest, script, components });
	const counted = app([...body, runs], { props, rest, script, components });
	/** @returns {Options | null} */
	const options = () => {
		if (r.chance(0.1)) return null;
		/** @type {Options} */
		const o = {};
		if (r.chance(0.8)) o.props = ['p', 'q', 'x'].filter(() => r.chance(0.6)).map((k) => [k, literal()]);
		if (r.chance(0.3)) o.idPrefix = r.pick(["'a'", "'a-b'", "'a--b'", "''"]);
		if (r.chance(0.5)) o.csp = r.pick([{ nonce: "'n0'" }, { hash: 'true' }, { nonce: "''", hash: 'true' }, { nonce: "'n'", hash: 'true' }, {}]);
		return o;
	};
	const reads = () => ['x', 'x', 'x'].map(() => r.pick(['head', 'body', 'html']));
	const what = { plain: 'without asynchronous work', await: 'with await expressions', hydratable: 'that calls hydratable' }[kind];
	const one = r.chance(0.5);
	test(`random-${String(seed).padStart(2, '0')}`, null, `Reading and awaiting render results of a random component ${what} gives what the model says (seed ${seed}, ${mode(async)})`,
		one ? counted : root, async, Array.from({ length: 6 }, () => {
			const o = options();
			return one ? r.chance(0.5) ? ops(...reads())(o) : ops('await', 'await')(o) : r.chance(0.5) ? ops(...reads(), 'await')(o) : ops('await', ...reads())(o);
		}));
}

/* ---------- output ---------- */

/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const old = new Set(walk(OUT).map((f) => path.relative(OUT, f)));
const tests = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;
if (check) {
	const bad = [...files].filter(([f, c]) => !old.has(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== c).map(([f]) => f)
		.concat([...old].filter((f) => !files.has(f)));
	if (bad.length) {
		console.error(`out of date: ${bad.join(', ')}`);
		process.exit(1);
	}
	console.log(`${tests} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, c] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), c);
	}
	console.log(`wrote ${tests} tests to ${path.relative(ROOT, OUT)}`);
}
