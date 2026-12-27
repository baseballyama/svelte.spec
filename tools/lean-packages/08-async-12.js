#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-12) for async expressions at every position of
 * async.suspending.positions, from the Lean model formal/lean/SvelteAsync/Pkg08Async12*.lean (`svelte-model
 * pkg-08-async-12`). The programs are in lib/08-async-12-programs.js; the model gives the DOM and the calls of `q`
 * after the mount and after each input.
 *
 * The components are then given to the model a second time as source text: it parses them, `comp`
 * (SvelteStatic/Pkg08Async12Positions.lean) turns the syntax into a template, and `svelte-model pkg-08-async-12-syntax`
 * runs it. The script fails if the two disagree, so the tests also check the function that the theorem
 * `suspending_positions` is about.
 *
 * The tests server-* have the components of the programs with `server: true`. The awaited HTML is what the model shows
 * when every call has settled (`nothing_left`), and the calls are those of the model, but for the expression of a `{#key}`
 * block, which the server does not evaluate (key.server.no-evaluation).
 *
 *   node tools/lean-packages/08-async-12.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { convert } from '../lean-check/convert.js';
import { PROGRAMS } from './lib/08-async-12-programs.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '08-async-12';
const OUT = path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

/** The tags that the values of a `svelte:element` stand for. */
const TAGS = [null, 'em', 'strong'];
/** What JavaScript does with the value of an expression at some positions: the functions that a component declares. */
const HELPERS = {
	items: "\t// the digits of n: a collection with one item for each\n\tconst items = (n) => (n ? [...String(n)].map(Number) : []);",
	tag: `\tconst tag = (n) => ${JSON.stringify(TAGS)}[n];`,
	titled: '\tconst titled = (n) => ({ title: n });',
	handler: '\tconst handler = (n) => () => console.log(n);'
};

// ---- the input of the model ----------------------------------------------------------------------

/** @param {any} n @returns {any} */
function modelNode(n) {
	const sub = (/** @type {any[]} */ l) => (l ?? []).map(modelNode);
	if ('gate' in n) {
		return {
			gate: n.items.map((/** @type {any} */ value, /** @type {number} */ part) =>
				n.gate === 'snippet' ? { pos: 'arg', part: part + 1, value } : n.spread?.includes(part) ? { pos: 'spread', value } : { pos: 'attr', name: `p${part}`, value }
			),
			body: sub(n.body)
		};
	}
	const out = { ...n };
	for (const k of ['children', 'then', 'else', 'body', 'pending', 'catch']) if (Array.isArray(n[k])) out[k] = sub(n[k]);
	return out;
}

// ---- the component -------------------------------------------------------------------------------

/**
 * The locals at a place of a component, the innermost first. A name with a `!` is one that the program does not have, but
 * the component does.
 * @param {string[]} scope
 */
const visible = (scope) => scope.filter((n) => !n.startsWith('!'));

/** The JavaScript source of an expression. @param {any} e @param {string[]} scope @returns {string} */
function js(e, scope) {
	if ('lit' in e) return String(e.lit);
	if ('src' in e) return `s${e.src}`;
	if ('loc' in e) return visible(scope)[e.loc];
	if ('q' in e) return `await q(${e.q}, ${js(e.req, scope)})`;
	return e.add.map((/** @type {any} */ x) => ('q' in x ? `(${js(x, scope)})` : js(x, scope))).join(' + ');
}

/** The same expression with the locals numbered as in the component. @param {any} e @param {string[]} scope @returns {any} */
function located(e, scope) {
	if ('loc' in e) return { loc: scope.indexOf(visible(scope)[e.loc]) };
	if ('q' in e) return { q: e.q, req: located(e.req, scope) };
	if ('add' in e) return { add: e.add.map((/** @type {any} */ x) => located(x, scope)) };
	return e;
}

/** The number that stands for a value that shows nothing. */
const NOTHING = -999;

/** What the marked expressions mean: `exprs`, or `args` for the call of a `{@render}` tag. @type {any[]} */
const marks = [];
/** Mark the place of an expression in the source text. @param {string} text @param {any} mark */
const mark = (text, mark) => `\u0001${marks.push(mark) - 1}\u0002${text}`;

/** Take the marks out of a source text. @param {string} marked */
function unmark(marked) {
	/** @type {{ exprs: any[], args: any[] }} */
	const tables = { exprs: [], args: [] };
	let text = '';
	for (const [k, piece] of marked.split('\u0001').entries()) {
		if (k === 0) {
			text += piece;
			continue;
		}
		const [n, rest] = piece.split('\u0002');
		const m = marks[Number(n)];
		if ('args' in m) tables.args.push({ at: text.length, value: m.args });
		else tables.exprs.push({ at: text.length, value: m.expr });
		text += rest;
	}
	return { text, tables };
}

/** @param {any[]} attrs @param {string[]} scope */
function attributes(attrs, scope) {
	/** @type {string[]} */
	const out = [];
	attrs.forEach((a, i) => {
		const value = js(a.value, scope);
		const at = (/** @type {string} */ text) => mark(text, { expr: located(a.value, scope) });
		if (a.pos === 'spread') out.push(`{...${at(`titled(${value})`)}}`);
		else if (a.pos === 'class') out.push(`class:${a.name}={${at(value)}}`);
		else if (a.pos === 'style') out.push(`style:${a.name}={${at(value)}}`);
		else if (a.name.startsWith('on')) out.push(`${a.name}={${at(`handler(${value})`)}}`);
		else if (a.part > 0) out.push(`${out.pop()?.slice(0, -1)}-{${at(value)}}"`);
		else out.push(attrs[i + 1]?.name === a.name && attrs[i + 1].part ? `${a.name}="{${at(value)}}"` : `${a.name}={${at(value)}}`);
	});
	return out.map((a) => ' ' + a).join('');
}

/** @param {any[]} nodes @param {string[]} outer @param {Map<string, string>} parts the files of the child components @returns {string} */
function markup(nodes, outer, parts) {
	let out = '';
	let scope = outer;
	for (const n of nodes) {
		const sub = (/** @type {any[]} */ l, /** @type {string[]} */ inner = scope) => markup(l, inner, parts);
		const local = `x${visible(scope).length}`;
		/** An expression; `wrap` is what the component does with its value. */
		const e = (/** @type {any} */ x, wrap = (/** @type {string} */ v) => v) => mark(wrap(js(x, scope)), { expr: located(x, scope) });
		const orElse = (/** @type {any[]} */ l) => (l.length ? `{:else}${sub(l)}` : '');
		if ('text' in n) out += `{${e(n.text)}}`;
		else if ('html' in n) out += `{@html ${e(n.html)}}`;
		else if ('el' in n) {
			const start = `<${n.el}${n.el === 'meta' ? ' name="formal"' : ''}${attributes(n.attrs, scope)}`;
			out += n.children.length || !/^(meta|svelte:.*)$/.test(n.el) ? `${start}>${sub(n.children)}</${n.el}>` : `${start} />`;
		} else if ('dyn' in n) out += `<svelte:element this={${e(n.dyn, (v) => `tag(${v})`)}}${attributes(n.attrs, scope)}>${sub(n.children)}</svelte:element>`;
		else if ('if' in n) {
			const [other] = n.else;
			out += `{#if ${e(n.if)}}${sub(n.then)}${other && 'if' in other ? `{:else if ${e(other.if)}}${sub(other.then)}${orElse(other.else)}` : orElse(n.else)}{/if}`;
		} else if ('each' in n) out += `{#each ${e(n.each, (v) => `items(${v})`)} as ${local}${n.keyed ? ` (${local})` : ''}}${sub(n.body, [local, ...scope])}${orElse(n.else)}{/each}`;
		else if ('key' in n) out += `{#key ${e(n.key)}}${sub(n.body)}{/key}`;
		else if ('awb' in n) {
			const reason =
				'catch' in n && n.catch.length
					? `{:catch error}{@const ${local} = ${mark('error.message', { expr: { loc: 0 } })}}${sub(n.catch, [local, '!error', ...scope])}`
					: '';
			out += `{#await ${e(n.awb)}}${sub(n.pending)}{:then ${local}}${sub(n.then, [local, ...scope])}${reason}{/await}`;
		} else if (n.gate === 'snippet') {
			const params = n.items.map((/** @type {any} */ _, /** @type {number} */ i) => `p${i}`);
			const call = `part(${n.items.map((/** @type {any} */ x) => js(x, scope)).join(', ')})`;
			out += `{#snippet part(${params.join(', ')})}${sub(n.body, params)}{/snippet}{@render ${mark(call, { args: n.items.map((/** @type {any} */ x) => located(x, scope)) })}}`;
		} else if (n.gate === 'component') {
			const props = n.items.map((/** @type {any} */ _, /** @type {number} */ i) => `p${i}`);
			parts.set('Child.svelte', `<script>\n\timport { q } from './calls.js';\n\n\tlet { ${props.join(', ')} } = $props();\n</script>\n\n${markup(n.body, props, parts)}\n`);
			out += `<Child${n.items.map((/** @type {any} */ x, /** @type {number} */ i) => (n.spread?.includes(i) ? ` {...${e(x, (v) => `{ p${i}: ${v} }`)}}` : ` p${i}={${e(x)}}`)).join('')} />`;
		} else if ('const' in n) {
			out += `{@const ${local} = ${e(n.const)}}`;
			scope = [local, ...scope];
		} else if (n.boundary) {
			const fail = n.attrs.length ? `{${mark('failing ? explode() : null', { expr: { lit: NOTHING } })}}` : '';
			const failed = n.failed ? `{#snippet failed(error)}<u>{${mark('error.message', { expr: { loc: 0 } })}}</u>{/snippet}` : '';
			out += `<svelte:boundary${attributes(n.attrs, scope)}>${sub(n.children)}${fail}${n.pending ? '{#snippet pending()}<i>pending</i>{/snippet}' : ''}${failed}</svelte:boundary>`;
		} else throw new Error(JSON.stringify(n));
	}
	return out;
}

/** The module that has the calls of `q`. */
const CALLS = `/** every call of \`q\`: its arguments, and its promise */
export const calls = [];

export function q(id, request) {
	return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject }));
}
`;

/** @param {string} name */
const global = (name) => `__formal_pkg_08_async_12_${name.replaceAll('-', '_')}`;

/** @param {any} p @param {Map<string, string>} parts */
function source(p, parts) {
	const text = markup(p.template, [], parts);
	const failing = text.includes('failing');
	return [
		'<script>',
		"\timport { calls, q } from './calls.js';",
		...(parts.has('Child.svelte') ? ["\timport Child from './Child.svelte';"] : []),
		'',
		...p.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
		...(failing ? ['\tlet failing = $state(false);', '\tconst explode = () => {', "\t\tthrow new Error('failing');", '\t};'] : []),
		'',
		...Object.entries(HELPERS).filter(([k]) => text.includes(`${k}(`)).map(([, v]) => v),
		`\tglobalThis.${global(p.name)} = {`,
		'\t\tcalls,',
		...(failing ? ['\t\tfail: () => (failing = true),'] : []),
		'\t\tupdate(writes) {',
		'\t\t\tfor (const [i, v] of writes) {',
		...p.sources.map((/** @type {number} */ _, /** @type {number} */ i) => `\t\t\t\tif (i === ${i}) s${i} = v;`),
		'\t\t\t}',
		'\t\t}',
		'\t};',
		'</script>',
		'',
		text,
		''
	].join('\n');
}

// ---- the expected values --------------------------------------------------------------------------

/**
 * What the DOM tokens of the model stand for: the markup, the content of `title` and of `meta`, and the values that the
 * listeners of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary` log. The model shows the reason of a
 * rejection at its position. In the programs, a `div` around it has nothing but a boundary with a `failed` snippet, which
 * shows the reason in place of its content (async.error.boundary).
 * @param {any[] | null} toks
 */
function observed(toks) {
	/** @type {{ html: string, title?: string, meta?: string, handlers: number[] }} */
	const out = { html: '', handlers: [] };
	/** @type {Array<{ name: string, html: string, attrs: Map<string, string>, reason?: number }>} */
	const stack = [{ name: '', html: '', attrs: new Map() }];
	let tag = '';
	for (const t of toks ?? []) {
		const top = stack[stack.length - 1];
		if (t === 'close') {
			stack.pop();
			if (top.reason !== undefined && top.name === 'div') top.html = `<u>${top.reason}</u>`;
			const outer = stack[stack.length - 1];
			if (top.name === 'title') out.title = top.html;
			else if (top.name === 'meta') out.meta = top.attrs.get('content');
			else if (!top.name.startsWith('svelte:')) outer.html += `<${top.name}${[...top.attrs].map(([k, v]) => ` ${k}="${v}"`).join('')}>${top.html}</${top.name}>`;
		} else if (t === 'snippet') top.html += '<i>pending</i>';
		else if ('open' in t) stack.push({ name: t.open || tag, html: '', attrs: new Map() });
		else if ('promise' in t) continue;
		else if ('thrown' in t) {
			const div = stack.findLast((e) => e.name === 'div');
			if (!div) throw new Error(`no boundary handles ${JSON.stringify(t)}`);
			div.reason ??= t.thrown;
		} else if (!('value' in t)) throw new Error(`not observable: ${JSON.stringify(t)}`);
		else if (t.value === NOTHING) continue;
		else if (t.pos === 'text' || t.pos === 'html') top.html += t.value;
		else if (t.pos === 'this') tag = TAGS[t.value] ?? '';
		else if (t.pos === 'attr' && t.name.startsWith('on')) out.handlers.push(t.value);
		else if (t.pos === 'attr') top.attrs.set(t.name, t.part ? `${top.attrs.get(t.name)}-${t.value}` : String(t.value));
		else if (t.pos === 'spread') top.attrs.set('title', t.value);
		else if (t.pos === 'class') top.attrs.set('class', t.value ? t.name : '');
		else if (t.pos === 'style') top.attrs.set('style', `${t.name}: ${t.value};`);
	}
	out.html = stack[0].html;
	return out;
}

/** @param {any} v */
const q = (v) => JSON.stringify(v);

/** @param {any} p @param {any} res */
function testSource(p, res) {
	const obs = (/** @type {any} */ s) => ({ ...observed(s.dom), calls: s.calls.map(String).sort() });
	const states = [res.mount, ...res.steps].map(obs);
	const text = q(p.template);
	const target = text.includes('onping');
	const boundary = text.includes('onerror');
	for (const s of states) if (!target && !boundary) delete (/** @type {any} */ (s).handlers);
	const extra = [];
	if (text.includes('"svelte:head"')) {
		extra.push('// when the content of `svelte:head` is inserted while the mount waits is not specified');
		extra.push("if (expected.title) assert.deepEqual([document.title, document.querySelector('meta[name=formal]').content], [expected.title, expected.meta], label + ': head');");
	}
	if (target) {
		extra.push("for (const t of [window, document, document.body, target.querySelector('button')]) t?.dispatchEvent(new Event('ping'));");
		extra.push("assert.deepEqual(logs.splice(0), expected.handlers, label + ': listeners');");
	}
	const last = states[states.length - 1];
	const end = boundary
		? `
		// the handler of the boundary is the one for the last value
		api.fail();
		for (let k = 0; k < 8; k++) await tick();
		assert.deepEqual(logs.splice(0), ${q(last.handlers)}, 'onerror');`
		: '';
	return `// Generated by tools/lean-packages/${KEY}.js from the Lean model of async expressions at every position of a
// template (formal/lean/SvelteAsync/Pkg08Async12*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * After the mount and after each input: the DOM, and the calls \`q(id, request)\` that were made, sorted. An input is an
 * update \`[source, value][]\`, or the settlement \`[id, request, n, value]\` of the promise of the n-th such call; a
 * negative value is a rejection.${target || boundary ? ' `handlers` are the values that the handlers log.' : ''}
 */
const mount = ${q(states[0])};
const steps = [
${states.slice(1).map((s, i) => `\t${q({ ...p.inputs[i], ...s })}`).join(',\n')}
];

export default defineTest({
	spec: ${q(p.spec)},
	description: ${q(`await expressions in the template: ${p.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick${target || boundary ? ', logs' : ''} }) {
		const api = globalThis.${global(p.name)};
		let made = 0;
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			assert.htmlEqual(target.innerHTML, expected.html, label + ': DOM');
			assert.deepEqual(api.calls.slice(made).map((c) => String(c.key)).sort(), expected.calls, label + ': calls');
			made = api.calls.length;${extra.map((l) => `\n\t\t\t${l}`).join('')}
		};
		await check('mount', mount);
		for (const [n, step] of steps.entries()) {
			if (step.update) api.update(step.update);
			else {
				const [id, request, k, value] = step.settle;
				const call = api.calls.filter((c) => String(c.key) === String([id, request]))[k];
				if (value < 0) call.reject(new Error(String(value)));
				else call.resolve(value);
			}
			await check('step ' + n + ': ' + JSON.stringify(step.update ?? step.settle), step);
		}${end}
	}
});
`;
}

// ---- the server ------------------------------------------------------------------------------------

/** The module that has the calls of `q` on the server: the later a call is, the sooner it settles. @param {string} name @param {Record<string, number>} values */
const serverCalls = (name, values) => `/** the value of every call of \`q\`, by its arguments */
const values = ${JSON.stringify(values)};
/** every call of \`q\`: its arguments */
export const calls = (globalThis.${global(`server-${name}`)}_calls = []);

export function q(id, request) {
	const key = String([id, request]);
	calls.push(key);
	return new Promise((resolve) => setTimeout(() => resolve(values[key]), Math.max(0, 40 - 5 * calls.length)));
}
`;

/** @param {any} p @param {any} dom @param {string[]} calls */
function serverTest(p, dom, calls) {
	const o = observed(dom);
	const head = o.title
		? `
		assert.ok(head.includes(${q(`<title>${o.title}</title>`)}), 'title');
		assert.ok(head.includes(${q(`content="${o.meta}"`)}), 'meta');`
		: '';
	return `// Generated by tools/lean-packages/${KEY}.js from the Lean model of async expressions at every position of a
// template (formal/lean/SvelteAsync/Pkg08Async12*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The calls \`q(id, request)\` that a render makes, sorted. */
const calls = ${q(calls)};

export default defineTest({
	spec: ${q([p.spec[0], 'async.ssr.await-render', 'async.ssr.order', ...(p.skipped ? ['key.server.no-evaluation'] : [])])},
	description: ${q(`await expressions in the template on the server: ${p.what} (generated from the Lean model)`)},
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: ${q(o.html)},

	testServer({ assert${head ? ', head' : ''} }) {
		assert.deepEqual([...globalThis.${global(`server-${p.name}`)}_calls].sort(), calls, 'calls');${head}
	}
});
`;
}

// ---- the model -------------------------------------------------------------------------------------

/** @param {string} command @param {any} input @returns {any[]} */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

const inputOf = (/** @type {any} */ p) => ({ sources: p.sources, template: p.template.map(modelNode), inputs: p.inputs });
const results = model(`pkg-${KEY}`, PROGRAMS.map(inputOf));

/** the components of the programs, and the meaning of their expressions */
const components = PROGRAMS.map((p) => {
	const parts = new Map();
	const main = unmark(source(p, parts));
	return { main, child: parts.has('Child.svelte') ? unmark(parts.get('Child.svelte')) : null };
});

// the same programs, from the source text of the components
{
	const texts = components.flatMap((c) => (c.child ? [c.main, c.child] : [c.main]));
	const items = texts.map((c) => astItem(c.text, { fragments: convert(c.text, { experimental: { async: true } }).syntax.fragments }));
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	const parsed = new Map(
		texts.map((c, i) => {
			if (!asts[i].ok) throw new Error(`the model does not parse a component: ${JSON.stringify(asts[i])}\n${c.text}`);
			return [c, { component: asts[i].component, ...c.tables }];
		})
	);
	const again = model(
		`pkg-${KEY}-syntax`,
		PROGRAMS.map((p, i) => ({ sources: p.sources, inputs: p.inputs, ...parsed.get(components[i].main), child: components[i].child ? parsed.get(components[i].child) : null }))
	);
	const seen = (/** @type {any} */ r) => JSON.stringify([r.mount, ...r.steps].map((s) => [s.dom && observed(s.dom), s.calls.map(String).sort()]));
	for (const [i, p] of PROGRAMS.entries())
		if (seen(again[i]) !== seen(results[i])) throw new Error(`${p.name}: \`comp\` gives another template than the program:\n${seen(again[i])}\n${seen(results[i])}`);
}

/** @type {Map<string, string>} */
const files = new Map();
for (const [i, p] of PROGRAMS.entries()) {
	const { main, child } = components[i];
	files.set(`${p.name}/main.svelte`, main.text);
	files.set(`${p.name}/calls.js`, CALLS);
	if (child) files.set(`${p.name}/Child.svelte`, child.text);
	files.set(`${p.name}/test.js`, testSource(p, results[i]));
	if (!p.server) continue;

	// settle every call that the mount makes, with the value of its first settlement in the program
	/** @type {Record<string, number>} */
	const values = {};
	for (const { settle } of p.inputs) if (settle) values[String(settle.slice(0, 2))] ??= settle[3];
	/** @type {any[]} */
	const inputs = [];
	/** @type {string[]} */
	let calls = [];
	let last;
	for (;;) {
		const [r] = model(`pkg-${KEY}`, [{ ...inputOf(p), inputs }]);
		const all = [r.mount, ...r.steps].flatMap((s) => s.calls);
		last = r.steps.at(-1) ?? r.mount;
		calls = all.map(String);
		if (all.length === inputs.length) break;
		const [id, request] = all[inputs.length];
		if (!(String([id, request]) in values)) throw new Error(`server-${p.name}: no value for q(${id}, ${request})`);
		const n = calls.slice(0, inputs.length).filter((c) => c === String([id, request])).length;
		inputs.push({ settle: [id, request, n, values[String([id, request])]] });
	}
	const made = calls.filter((c) => !p.skipped?.includes(Number(c.split(',')[0])));
	const name = `server-${p.name}`;
	files.set(`${name}/main.svelte`, main.text);
	files.set(`${name}/calls.js`, serverCalls(p.name, Object.fromEntries([...new Set(made)].map((c) => [c, values[c]]))));
	if (child) files.set(`${name}/Child.svelte`, child.text);
	files.set(`${name}/test.js`, serverTest(p, last.dom, made.sort()));
}
const count = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;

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
	console.log(`${KEY}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${count} tests`);
}
