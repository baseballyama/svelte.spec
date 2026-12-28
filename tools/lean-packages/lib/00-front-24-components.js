/**
 * Components of the machine of packages 00-front-19, 00-front-22 and 00-front-24 as data: the input of the commands of
 * svelte-model, the Svelte source, tests that compare the log and the DOM after each step, and random components.
 * The programs are written as in tools/lean-packages/00-front-22.js.
 */

/**
 * @param {string} MARK the first line of the files
 * @param {(input: any) => any} model runs the command
 */
export function components(MARK, model) {
/** @type {Map<string, string>} */
const files = new Map();
// ---- programs ------------------------------------------------------------------------------------
/**
 * An expression: the name of a variable, a number, a Boolean, null (undefined), { s: text }, { list: numbers },
 * { add: [a, b] }, { eq: [a, b] } or { cond: [c, a, b] }.
 * @typedef {any} E
 * @typedef {any} A a statement of a function: { log: label, e } or { set: name, e }
 * @typedef {any} S a statement of a script: { state: name, e }, { derived: name, e }, { log: label, e } or
 *   { eff: kind, l, fn, td }
 * @typedef {any} N a template node: { text: [...] }, { el: tag, attrs, click, hooks, kids },
 *   { dyn: e, attrs, click, hooks, kids }, { if: e, a, b }, { each: e, as, keyed, body }, { key: e, body },
 *   { const: name, e }, { snippet: name, params, body, rec }, { render: name, args }, { boundary: kids }, { html: e } or
 *   { comp: C, props: { name: e } | { name: { bind: name } }, pass: { name: snippet }, children: kids }
 * @typedef {{ props: string[], bindable?: string[], snippets?: string[], script: S[], body: N[] }} C a component;
 *   `snippets` are the props that are snippets
 */
const text = (/** @type {any[]} */ ...parts) => ({ text: parts });
const el = (/** @type {string} */ tag, /** @type {any} */ o, /** @type {N[]} */ ...kids) => ({ el: tag, ...o, kids });
const dyn = (/** @type {E} */ e, /** @type {any} */ o, /** @type {N[]} */ ...kids) => ({ dyn: e, ...o, kids });
const when = (/** @type {E} */ e, /** @type {N[]} */ a, /** @type {N[]} */ b = []) => ({ if: e, a, b });
const each = (/** @type {E} */ e, /** @type {string} */ as, /** @type {boolean} */ keyed, /** @type {N[]} */ ...body) => ({ each: e, as, keyed, body });
const key = (/** @type {E} */ e, /** @type {N[]} */ ...body) => ({ key: e, body });
const constant = (/** @type {string} */ x, /** @type {E} */ e) => ({ const: x, e });
const snippet = (/** @type {string} */ x, /** @type {string[]} */ params, /** @type {N[]} */ ...body) => ({ snippet: x, params, body });
const recursive = (/** @type {string} */ x, /** @type {string[]} */ params, /** @type {N[]} */ ...body) => ({ snippet: x, params, body, rec: true });
const html = (/** @type {E} */ e) => ({ html: e });
const render = (/** @type {string} */ x, /** @type {E[]} */ ...args) => ({ render: x, args });
const boundary = (/** @type {N[]} */ ...kids) => ({ boundary: kids });
const use = (/** @type {C} */ comp, /** @type {any} */ props = {}, /** @type {any} */ o = {}) => ({ comp, props, ...o });
const log = (/** @type {number} */ l, /** @type {E} */ e) => ({ log: l, e });
const set = (/** @type {string} */ x, /** @type {E} */ e) => ({ set: x, e });
const state = (/** @type {string} */ x, /** @type {E} */ e) => ({ state: x, e });
const derived = (/** @type {string} */ x, /** @type {E} */ e) => ({ derived: x, e });
const eff = (/** @type {string} */ kind) => (/** @type {number} */ l, /** @type {A[]} */ ...fn) => ({ eff: kind, l, fn, td: kind !== 'destroy' });
const pre = eff('pre'), user = eff('user'), mount = eff('mount');
const destroy = (/** @type {number} */ l) => ({ eff: 'destroy', l, fn: [], td: false });
const attach = (/** @type {number} */ l, /** @type {A[]} */ ...fn) => ({ use: false, l, fn, td: true });
const action = (/** @type {number} */ l, /** @type {A[]} */ ...fn) => ({ use: true, l, fn, td: true });
const add = (/** @type {E} */ a, /** @type {E} */ b) => ({ add: [a, b] });
const eq = (/** @type {E} */ a, /** @type {E} */ b) => ({ eq: [a, b] });
const cond = (/** @type {E} */ c, /** @type {E} */ a, /** @type {E} */ b) => ({ cond: [c, a, b] });
const list = (/** @type {number[]} */ ...xs) => ({ list: xs });

// ---- to the model --------------------------------------------------------------------------------
/**
 * A scope: the names of its variables and of its snippets, by number. A name that the source text cannot use at a
 * place (a variable of the parent of a component, the key of a block) has a number, but no name here.
 * @typedef {{ vars: string[], snips: string[][] }} Scope
 */
const lit = (/** @type {any} */ v) => ({ lit: { v } });
/** @param {Scope} sc @param {string} x */
const index = (sc, x) => {
	const i = sc.vars.lastIndexOf(x);
	if (i < 0) throw new Error(`no variable ${x}`);
	return i;
};
/** @param {Scope} sc @param {...string} xs @returns {Scope} */
const more = (sc, ...xs) => ({ ...sc, vars: [...sc.vars, ...xs] });
/** @param {Scope} sc @param {E} e @returns {any} */
function mExp(sc, e) {
	if (e === null) return lit('undef');
	if (typeof e === 'boolean') return lit({ bool: { b: e } });
	if (typeof e === 'number') return lit({ num: { n: e } });
	if (typeof e === 'string') return { var: { i: index(sc, e) } };
	if (e.s !== undefined) return lit({ str: { s: e.s } });
	if (e.list) return lit({ list: { xs: e.list } });
	if (e.add) return { add: { a: mExp(sc, e.add[0]), b: mExp(sc, e.add[1]) } };
	if (e.eq) return { eq: { a: mExp(sc, e.eq[0]), b: mExp(sc, e.eq[1]) } };
	return { cond: { c: mExp(sc, e.cond[0]), a: mExp(sc, e.cond[1]), b: mExp(sc, e.cond[2]) } };
}
const mAct = (/** @type {Scope} */ sc) => (/** @type {A} */ a) =>
	a.set ? { set: { x: index(sc, a.set), e: mExp(sc, a.e) } } : { log: { l: a.log, e: mExp(sc, a.e) } };
/** @param {Scope} sc @param {S[]} script @returns {[any[], Scope]} */
function mScript(sc, script) {
	const out = [];
	for (const s of script) {
		if (s.state) {
			out.push({ state: { e: mExp(sc, s.e) } });
			sc = more(sc, s.state);
		} else if (s.derived) {
			out.push({ derived: { e: mExp(sc, s.e) } });
			sc = more(sc, s.derived);
		} else if (s.eff) out.push({ eff: { k: s.eff, l: s.l, fn: s.fn.map(mAct(sc)), td: s.td } });
		else out.push({ log: { l: s.log, e: mExp(sc, s.e) } });
	}
	return [out, sc];
}
/** @param {Scope} sc @param {any} p */
const mPart = (sc, p) => (typeof p === 'object' && p !== null && 't' in p ? lit({ str: { s: p.t } }) : mExp(sc, p));
/** @param {Scope} sc @param {N} n */
const mElement = (sc, n) => ({
	attrs: Object.entries(n.attrs ?? {}).map(([k, e]) => [k, mExp(sc, e)]),
	click: n.click ? n.click.map(mAct(sc)) : null,
	hooks: (n.hooks ?? []).map((/** @type {any} */ h) => ({ ...h, fn: h.fn.map(mAct(sc)) })),
	kids: mFragment(sc, n.kids)
});
/**
 * A fragment. The const tags come first, then the snippet blocks, each with the rest as its content.
 * @param {Scope} sc @param {N[]} ns @returns {any[]}
 */
function mFragment(sc, ns) {
	const i = ns.findIndex((n) => n.const);
	const j = i >= 0 ? i : ns.findIndex((n) => n.snippet);
	if (j < 0) return ns.map((n) => mNode(sc, n));
	const n = ns[j];
	const rest = ns.filter((_, k) => k !== j);
	if (n.const) return [{ const: { e: mExp(sc, n.e), rest: mFragment(more(sc, n.const), rest) } }];
	const own = { ...sc, snips: [...sc.snips, [n.snippet]] };
	return [{ [n.rec ? 'srec' : 'snippet']: { n: n.params.length, body: mFragment(more(n.rec ? own : sc, ...n.params), n.body), rest: mFragment(own, rest) } }];
}
/** @param {Scope} sc @param {N} n @returns {any} */
function mNode(sc, n) {
	if (n.text) {
		// a text run is one String; a run of one expression is that expression
		const parts = n.text.map((/** @type {any} */ p) => mPart(sc, p));
		return { text: { e: parts.reduce((/** @type {any} */ a, /** @type {any} */ b) => ({ cat: { a, b } })) } };
	}
	if ('html' in n) return { html: { ns: 'html', e: mExp(sc, n.html) } };
	if (n.el) return { el: { tag: n.el, ...mElement(sc, n) } };
	if ('dyn' in n) return { dyn: { ns: 'html', this: mExp(sc, n.dyn), ...mElement(more(sc, '#element'), n) } };
	if ('if' in n) return { ifb: { c: mExp(sc, n.if), a: mFragment(sc, n.a), b: mFragment(sc, n.b) } };
	if (n.each) return { each: { keyed: n.keyed, e: mExp(sc, n.each), body: mFragment(more(sc, n.as), n.body) } };
	if ('key' in n) return { key: { e: mExp(sc, n.key), body: mFragment(more(sc, '#key'), n.body) } };
	if (n.boundary) return { boundary: { kids: mFragment(sc, n.boundary) } };
	if (n.render) {
		const i = sc.snips.findLastIndex((x) => x.includes(n.render));
		if (i < 0) throw new Error(`no snippet ${n.render}`);
		return { render: { i, args: n.args.map((/** @type {E} */ e) => mExp(sc, e)) } };
	}
	if (n.children) {
		// the content of a component is the snippet `children`
		const { children, ...rest } = n;
		return { snippet: { n: 0, body: mFragment(sc, children), rest: [mNode({ ...sc, snips: [...sc.snips, ['#children']] }, { ...rest, pass: { ...n.pass, children: '#children' } })] } };
	}
	const props = n.comp.props.map((/** @type {string} */ p) => {
		const e = n.props[p] ?? null;
		return e !== null && typeof e === 'object' && e.bind ? [mExp(sc, e.bind), true] : [mExp(sc, e), false];
	});
	const pass = Object.entries(n.pass ?? {}).map(([k, x]) => [k, sc.snips.findLastIndex((y) => y.includes(/** @type {string} */ (x)))]);
	const inner = { vars: [...sc.vars.map(() => '#parent'), ...n.comp.props], snips: sc.snips.map((_, i) => pass.filter((p) => p[1] === i).map((p) => /** @type {string} */ (p[0]))) };
	const [script, body] = mScript(inner, n.comp.script);
	return { comp: { props, script, body: mFragment(body, n.comp.body) } };
}
const mVal = (/** @type {any} */ v) => mExp({ vars: [], snips: [] }, typeof v === 'string' ? { s: v } : v).lit.v;
/** @param {C} root @param {any} props */
const mApp = (root, props) => {
	const [script, sc] = mScript({ vars: [...root.props], snips: [] }, root.script);
	return { props: root.props.map((p) => mVal(props[p] ?? null)), script, body: mFragment(sc, root.body), fuel: 7 };
};

// ---- to Svelte -----------------------------------------------------------------------------------
/** @param {E} e @returns {string} */
const js = (e) =>
	e === null ? 'undefined'
	: typeof e !== 'object' ? String(e)
	: e.s !== undefined ? JSON.stringify(e.s)
	: e.list ? JSON.stringify(e.list)
	: e.add ? `(${js(e.add[0])} + ${js(e.add[1])})`
	: e.eq ? `(${js(e.eq[0])} === ${js(e.eq[1])})`
	: `(${js(e.cond[0])} ? ${js(e.cond[1])} : ${js(e.cond[2])})`;
const jsAct = (/** @type {boolean} */ effect) => (/** @type {A} */ a) =>
	a.set ? `${a.set} = ${effect && typeof a.e !== 'number' ? `untrack(() => ${js(a.e)})` : js(a.e)};` : `console.log(${a.log}, ${js(a.e)});`;
const seen = `document.querySelector('main').textContent`;
/** The function of an effect, an attachment or an action. @param {any} s @param {boolean} dom */
const jsFn = (s, dom) =>
	`() => { ${[`console.log(${s.l}, ${dom ? seen : `'pre'`});`, ...s.fn.map(jsAct(true)), ...(s.td ? [`return () => console.log(${s.l}, 'stop');`] : [])].join(' ')} }`;
/** @param {S} s */
function jsStmt(s) {
	if (s.state) return `let ${s.state} = ${s.e?.list ? '$state.raw' : '$state'}(${js(s.e)});`;
	if (s.derived) return `let ${s.derived} = $derived(${js(s.e)});`;
	if (s.log !== undefined) return `console.log(${s.log}, ${js(s.e)});`;
	if (s.eff === 'destroy') return `onDestroy(() => console.log(${s.l}, 'stop'));`;
	return `${s.eff === 'pre' ? '$effect.pre' : s.eff === 'user' ? '$effect' : 'onMount'}(${jsFn(s, s.eff !== 'pre')});`;
}
const esc = (/** @type {string} */ t) => t.replaceAll('&', '&amp;').replaceAll('<', '&lt;');

const VOID = new Set(['img', 'link', 'input', 'br']);

/** Write the files of a component. @param {string} dir @param {C} root @param {string} [top] the file of the root */
function emit(dir, root, top = 'main.svelte') {
	/** @type {Map<C, string>} */
	const names = new Map();
	/** @param {C} c @param {string} file @param {string} extra */
	const component = (c, file, extra) => {
		/** @type {Set<string>} */
		const imports = new Set();
		const all = (/** @type {N[]} */ ns) => ns.map(node).join('');
		/** @param {N} n */
		const start = (n) =>
			Object.entries(n.attrs ?? {}).map(([k, e]) => ` ${k}={${js(e)}}`).join('') +
			(n.click ? ` onclick={() => { ${n.click.map(jsAct(false)).join(' ')} }}` : '') +
			(n.hooks ?? []).map((/** @type {any} */ h) => (h.use ? ` use:act={${jsFn(h, true)}}` : ` {@attach ${jsFn(h, true)}}`)).join('');
		/** @param {N} n @returns {string} */
		const node = (n) => {
			if (n.text) return n.text.map((/** @type {any} */ p) => (typeof p === 'object' && p !== null && 't' in p ? esc(p.t) : `{${js(p)}}`)).join('');
			if ('html' in n) return `{@html ${js(n.html)}}`;
			if (n.el) return VOID.has(n.el) ? `<${n.el}${start(n)} />` : `<${n.el}${start(n)}>${all(n.kids)}</${n.el}>`;
			if ('dyn' in n) return `<svelte:element this={${js(n.dyn)}}${start(n)}>${all(n.kids)}</svelte:element>`;
			if ('if' in n) return `{#if ${js(n.if)}}${all(n.a)}${n.b.length ? `{:else}${all(n.b)}` : ''}{/if}`;
			if (n.each) return `{#each ${js(n.each)} as ${n.as}${n.keyed ? ` (${n.as})` : ''}}${all(n.body)}{/each}`;
			if ('key' in n) return `{#key ${js(n.key)}}${all(n.body)}{/key}`;
			if (n.const) return `{@const ${n.const} = ${js(n.e)}}`;
			if (n.snippet) return `{#snippet ${n.snippet}(${n.params.join(', ')})}${all(n.body)}{/snippet}`;
			if (n.render) return `{@render ${n.render}(${n.args.map(js).join(', ')})}`;
			if (n.boundary) return `<svelte:boundary>${all(n.boundary)}</svelte:boundary>`;
			let name = names.get(n.comp);
			if (!name) {
				name = `C${names.size + 1}`;
				names.set(n.comp, name);
				component(n.comp, `${name}.svelte`, '');
			}
			imports.add(name);
			const props = Object.entries(n.props).map(([k, e]) =>
				e !== null && typeof e === 'object' && /** @type {any} */ (e).bind ? ` bind:${k}={${/** @type {any} */ (e).bind}}` : ` ${k}={${js(e)}}`);
			const snips = Object.entries(n.pass ?? {}).map(([k, x]) => ` ${k}={${x}}`);
			return `<${name}${props.join('')}${snips.join('')}${n.children ? `>${all(n.children)}</${name}>` : ' />'}`;
		};
		const body = all(c.body);
		const script = c.script.map(jsStmt);
		const code = script.join('\n') + extra + body;
		const api = ['onMount', 'onDestroy', 'untrack', 'unmount'].filter((x) => code.includes(`${x}(`));
		const props = [...c.props.map((p) => (c.bindable?.includes(p) ? `${p} = $bindable()` : p)), ...(c.snippets ?? [])];
		const lines = [
			...(api.length ? [`import { ${api.join(', ')} } from 'svelte';`] : []),
			...[...imports].sort().map((x) => `import ${x} from './${x}.svelte';`),
			...(props.length ? [`let { ${props.join(', ')} } = $props();`] : []),
			...(body.includes('use:act') ? ['const act = (_, run) => ({ destroy: run() });'] : []),
			...script,
			...(extra ? [extra] : [])
		];
		files.set(`${dir}/${file}`, `<!-- ${MARK} -->\n<svelte:options runes />\n\n<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n${body}\n`);
	};
	component(root, top, 'export function stop(app) { unmount(app); }');
}

/** The runtime code that every test shares: a step, and the log and the DOM that the model gives for it. */
const DRIVER = `	test({ target, assert, flushSync, instance, logs }) {
		const html = () => target.innerHTML;
		assert.deepEqual(logs, start.log, 'mount');
		assert.htmlEqual(html(), start.html, 'mount');
		steps.forEach((s, i) => {
			logs.length = 0;
			if (s.do === 'flush') flushSync();
			else if (s.do === 'unmount') instance.stop(instance);
			else target.querySelectorAll('*')[s.do].dispatchEvent(new Event('click', { bubbles: true }));
			assert.deepEqual(logs, s.log, \`log of step \${i} (\${s.do})\`);
			assert.htmlEqual(html(), s.html, \`DOM after step \${i} (\${s.do})\`);
		});
	}
`;

const SPEC = ['conformance.runtime.client', 'conformance.profile.hydration'];
const toModel = (/** @type {any} */ o) => (typeof o === 'number' ? { click: { i: o } } : o === 'flush' ? { flush: { k: 12 } } : o);

/** console.log(l, undefined) is recorded with undefined @param {any} v */
const show = (v) => JSON.stringify(v).replaceAll(',null]', ',undefined]');

/** The input of the model. @param {any} app @param {any[]} ops @param {any} [server] */
const input = (app, ops, server) => ({ app, ops: ['flush', ...ops].map(toModel), ...(server ? { server } : {}), ...(/"(html|srec)":/.test(JSON.stringify(app)) ? { page: true } : {}) });

/**
 * @param {string} name @param {string} description
 * @param {C} root @param {any} props the values of the props of the root
 * @param {(number | 'flush' | 'unmount')[]} ops
 * @param {boolean} [quiet] skip a program whose flush does not end
 */
function component(name, description, root, props, ops, quiet = false) {
	const out = model(input(mApp(root, props), ops));
	if (!out.fits || out.client.some((/** @type {any} */ s) => s.threw)) {
		if (quiet) return false;
		throw new Error(`${name}: a flush did not end`);
	}
	if (JSON.stringify(out.client) !== JSON.stringify(out.hydrate)) throw new Error(`${name}: mount and hydration differ`);
	const [m, f, ...rest] = out.client;
	const steps = ops.map((o, i) => ({ do: o, log: rest[i].log, html: rest[i].html }));
	const start = { log: [...m.log, ...f.log], html: f.html };
	emit(name, root);
	files.set(`${name}/test.js`, `// ${MARK}
import { defineTest } from '#harness';

/** the log and the DOM after mount() or hydrate() and flushSync() */
const start = ${show(start)};
/** a click on the element with this number, a flush or unmount(), then the log and the DOM */
const steps = [
${steps.map((s) => `\t${show(s)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(SPEC)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	props: ${JSON.stringify(props)},
	ssrHtml: ${JSON.stringify(out.server)},
${DRIVER}});
`);
	return true;
}

/**
 * A component with flushes that throw. How often its effects run before that depends on the limit, so the test compares no log of
 * such a flush and none of the next flush that runs something, and after a throw it compares the DOM with the one before the step.
 * @param {string} name @param {string} description @param {C} root @param {(number | 'flush' | 'unmount')[]} ops
 */
function throwing(name, description, root, ops) {
	const out = model(input(mApp(root, {}), ops));
	if (!out.client.some((/** @type {any} */ s) => s.threw)) throw new Error(`${name}: no flush throws`);
	// Annex E: whether effects that a throw left in a branch that no later write reaches run in the next flush
	if (out.open) throw new Error(`${name}: the steps after a throw are implementation-defined`);
	if (JSON.stringify(out.client) !== JSON.stringify(out.hydrate)) throw new Error(`${name}: mount and hydration differ`);
	const [m, f, ...rest] = out.client;
	let after = false;
	const steps = ops.map((o, i) => {
		const s = rest[i];
		if (s.threw) after = true;
		else if (after && s.html !== rest[i - 1].html) {
			after = false;
			return { do: o, html: s.html };
		}
		return s.threw ? { do: o, throws: true } : after ? { do: o, log: s.log, same: true } : { do: o, log: s.log, html: s.html };
	});
	emit(name, root);
	files.set(`${name}/test.js`, `// ${MARK}
import { defineTest } from '#harness';

/** the log and the DOM after mount() or hydrate() and flushSync() */
const start = ${show({ log: [...m.log, ...f.log], html: f.html })};
/**
 * a click on the element with this number, a flush or unmount(), then: it throws, or the log (if it does not depend on the limit)
 * and the DOM, or that the DOM is the same as before
 */
const steps = [
${steps.map((s) => `\t${show(s)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(SPEC)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	ssrHtml: ${JSON.stringify(out.server)},
	test({ target, assert, flushSync, instance, logs }) {
		assert.deepEqual(logs, start.log, 'mount');
		assert.htmlEqual(target.innerHTML, start.html, 'mount');
		steps.forEach((s, i) => {
			logs.length = 0;
			const before = target.innerHTML;
			const what = \`step \${i} (\${s.do})\`;
			if (s.throws) return assert.throws(() => flushSync(), /effect_update_depth_exceeded/, what);
			if (s.do === 'flush') flushSync();
			else if (s.do === 'unmount') instance.stop(instance);
			else target.querySelectorAll('*')[s.do].dispatchEvent(new Event('click', { bubbles: true }));
			if (s.log) assert.deepEqual(logs, s.log, \`log of \${what}\`);
			assert.htmlEqual(target.innerHTML, s.same ? before : s.html, \`DOM after \${what}\`);
		});
	}
});
`);
}

/**
 * A component that is hydrated with the props `props` on what the server rendered with the props `server`: the elements that are kept,
 * the DOM that hydration leaves and its warnings, and, if hydration repairs all differences, the operations.
 * @param {string} name @param {string} description @param {C} root @param {any} server @param {any} props
 * @param {(number | 'flush' | 'unmount')[]} ops
 * @param {boolean} [quiet] skip a program whose flush does not end
 */
function hydrated(name, description, root, server, props, ops, quiet = false) {
	const out = model(input(mApp(root, props), ops, mApp(root, server)));
	const [m, f, ...rest] = out.client;
	if (!out.fits || out.client.some((/** @type {any} */ s) => s.threw)) {
		if (quiet) return false;
		throw new Error(`${name}: a flush did not end`);
	}
	if (!out.adopt.repaired && ops.length && JSON.stringify(server) !== JSON.stringify(props)) throw new Error(`${name}: the model has no steps after a difference that stays`);
	const steps = ops.map((o, i) => ({ do: o, log: rest[i].log, html: rest[i].html }));
	emit(name, root, 'App.svelte');
	files.set(`${name}/main.svelte`, `<!-- ${MARK} -->\n<svelte:options runes />\n\n<script>\n\timport * as svelte from 'svelte';\n\timport App from './App.svelte';\n\tlet props = $props();\n\t// the server output, before the effects of the first instance change it\n\tconst server = globalThis.document?.querySelector('main').innerHTML;\n\texport const api = { svelte, App, server };\n</script>\n\n<App {...props} />\n`);
	files.set(`${name}/test.js`, `// ${MARK}
import { defineTest } from '#harness';

/** what hydrate() leaves: the DOM, and for each element its number in the server output (-1 for a new one) */
const adopted = ${JSON.stringify({ html: out.adopt.html, kept: out.adopt.kept.map((/** @type {any} */ x) => x ?? -1) })};
/** the log after hydrate() and flushSync() */
const start = ${show([...m.log, ...f.log])};
/** a click on the element with this number, a flush or unmount(), then the log and the DOM */
const steps = [${steps.map((s) => `\n\t${show(s)}`).join(',')}${steps.length ? '\n' : ''}];
const warns = ${JSON.stringify([...out.adopt.warns].sort())};

export default defineTest({
	spec: ${JSON.stringify(SPEC)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: ${!quiet} },
	props: ${JSON.stringify(server)},
	ssrHtml: ${JSON.stringify(out.server)},
	runtimeWarnings: warns,
	test({ target, document, assert, flushSync, instance, logs }) {
		const { svelte, App, server } = instance.api;
		// another instance is hydrated over the server output with the values of the client
		const root = document.createElement('main');
		root.innerHTML = server;
		target.replaceWith(root);
		const all = () => [...root.querySelectorAll('*')];
		const old = all();
		let app;
		try {
			logs.length = 0;
			app = svelte.hydrate(App, { target: root, props: ${JSON.stringify(props)} });
			assert.htmlEqual(root.innerHTML, adopted.html, 'hydrate');
			assert.deepEqual(all().map((e) => old.indexOf(e)), adopted.kept, 'the elements that are kept');
			flushSync();
			assert.deepEqual(logs, start, 'log of hydrate');
			steps.forEach((s, i) => {
				logs.length = 0;
				if (s.do === 'flush') flushSync();
				else if (s.do === 'unmount') {
					svelte.unmount(app);
					app = undefined;
				} else all()[s.do].dispatchEvent(new Event('click', { bubbles: true }));
				assert.deepEqual(logs, s.log, \`log of step \${i} (\${s.do})\`);
				assert.htmlEqual(root.innerHTML, s.html, \`DOM after step \${i} (\${s.do})\`);
			});
		} finally {
			if (app) svelte.unmount(app);
			root.replaceWith(target);
		}
	}
});
`);
	return true;
}

// ---- random components ---------------------------------------------------------------------------
/** @param {number} seed */
function random(seed) {
	let s = (seed * 2654435761) >>> 0 || 1;
	const next = () => {
		s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0;
		return s;
	};
	const below = (/** @type {number} */ n) => next() % n;
	const pick = (/** @type {any[]} */ xs) => xs[below(xs.length)];
	let label = 0;
	let vars = 0;
	let size = 0;
	const fresh = (/** @type {string} */ p) => `${p}${++vars}`;
	/**
	 * The variables by the type of their values, those that can be assigned, and the snippets with their numbers of parameters.
	 * @typedef {{ nums: string[], flags: string[], lists: string[], sets: string[], snips: [string, number][] }} Sc
	 */
	const num = (/** @type {Sc} */ sc, d = 2) => /** @returns {E} */ {
		const r = below(8);
		if (d === 0 || r < 4) return sc.nums.length && r !== 0 ? pick(sc.nums) : below(4);
		if (r < 6) return add(num(sc, d - 1), num(sc, d - 1));
		return cond(flag(sc, d - 1), num(sc, d - 1), num(sc, d - 1));
	};
	/** @returns {E} */
	const flag = (/** @type {Sc} */ sc, d = 1) => (sc.lists.length && below(5) === 0 ? eq(array(sc), pick(sc.lists)) : sc.flags.length && below(3) ? pick(sc.flags) : eq(num(sc, d ? d - 1 : 0), below(4)));
	const lists = () => list(...[1, 2, 3, 4].map((x) => ({ x, r: next() })).sort((a, b) => a.r - b.r).slice(0, below(5)).map((x) => x.x));
	/** An array: a variable, a new one, or one of two. @returns {E} */
	const array = (/** @type {Sc} */ sc, d = 1) => {
		const r = below(6);
		return r < 3 && sc.lists.length ? pick(sc.lists) : r === 5 && d ? cond(num(sc, 0), array(sc, 0), array(sc, 0)) : lists();
	};
	/** @returns {A} */
	const write = (/** @type {Sc} */ sc) => {
		const x = pick(sc.sets);
		return set(x, sc.lists.includes(x) ? array(sc) : sc.flags.includes(x) ? (below(2) ? eq(x, false) : flag(sc)) : below(2) ? add(x, 1) : num(sc));
	};
	const writes = seed % 4 !== 0;
	/**
	 * The value of a prop or of an argument: a variable or a number. With another expression, whether a
	 * child notices a change that gives the same value is not specified (Annex E: how often it is evaluated).
	 * @returns {E}
	 */
	const simple = (/** @type {Sc} */ sc) => (sc.nums.length === 0 || below(5) === 0 ? below(4) : pick(sc.nums));
	const hooks = (/** @type {Sc} */ sc) => {
		if (below(3)) return undefined;
		return Array.from({ length: 1 + below(2) }, () => ({ use: !!below(2), l: ++label, fn: below(3) ? [log(++label, num(sc))] : [], td: !!below(4) }));
	};
	/** @returns {C} */
	const comp = (/** @type {number} */ depth, /** @type {number} */ nprops, /** @type {boolean} */ bound, /** @type {[string, number][]} */ snips) => {
		const props = Array.from({ length: nprops }, () => fresh('p'));
		const b = bound ? [fresh('b')] : [];
		/** @type {Sc} */
		const sc = { nums: [...props, ...b], flags: [], lists: [], sets: [...b], snips };
		/** @type {S[]} */
		const script = [];
		for (let i = 1 + below(3); i > 0; i--) {
			const x = fresh('v');
			const r = below(5);
			if (r === 0) { script.push(state(x, lists())); sc.lists.push(x); }
			else if (r === 1) { script.push(state(x, !!below(2))); sc.flags.push(x); }
			else { script.push(state(x, num(sc, 1))); sc.nums.push(x); }
			sc.sets.push(x);
			if (below(3) === 0) {
				const d = fresh('d');
				if (sc.lists.length && below(3) === 0) { script.push(derived(d, array(sc))); sc.lists.push(d); }
				else if (below(2)) { script.push(derived(d, num(sc))); sc.nums.push(d); }
				else { script.push(derived(d, flag(sc))); sc.flags.push(d); }
			}
		}
		for (let i = below(3); i > 0; i--) {
			const l = ++label;
			const acts = Array.from({ length: below(3) }, () => log(++label, below(3) ? num(sc) : flag(sc)));
			const r = below(6);
			if (r === 0) script.push(log(l, num(sc)));
			else if (r === 1) script.push(pre(l, ...acts));
			else if (r === 2) script.push(mount(l, ...acts));
			else if (r === 3) script.push(destroy(l));
			else {
				if (writes && below(2)) {
					// values that do not depend on themselves, so that the flush ends; blocks run in the order of the writes
					for (let j = 1 + below(3); j > 0; j--) {
						const x = pick(sc.sets);
						if (acts.some((a) => a.set === x)) continue;
						acts.push(set(x, sc.lists.includes(x) ? lists() : sc.flags.includes(x) ? !!below(2) : below(5)));
					}
					// no derived: the reference does not run an effect again that read a derived before and after its own write
					// (sec-annex-f-inv-read-version)
					if (below(2)) acts.push(log(++label, num({ ...sc, nums: sc.nums.filter((y) => sc.sets.includes(y)), flags: [], lists: [] })));
				}
				script.push(user(l, ...acts));
			}
		}
		return { props: [...props, ...b], bindable: b, snippets: snips.map((x) => x[0]), script, body: fragment(sc, depth) };
	};
	/** @returns {N[]} */
	const fragment = (/** @type {Sc} */ sc, /** @type {number} */ depth, constants = false) => {
		/** @type {N[]} */
		const out = [];
		if (constants && below(3) === 0) {
			const x = fresh('c');
			out.push(constant(x, num(sc)));
			sc = { ...sc, nums: [...sc.nums, x] };
		}
		if (depth > 0 && below(3) === 0) {
			const x = fresh('s');
			const params = Array.from({ length: below(3) }, () => fresh('a'));
			out.push(snippet(x, params, ...fragment({ ...sc, nums: [...sc.nums, ...params] }, depth - 1, true)));
			sc = { ...sc, snips: [...sc.snips, [x, params.length]] };
		}
		for (let i = 1 + below(3); i > 0; i--) {
			const n = tmpl(sc, depth);
			if (n.text && out.length && out[out.length - 1].text) continue;
			out.push(n);
		}
		return out;
	};
	/** @returns {any} */
	const start = (/** @type {Sc} */ sc) => ({
		attrs: below(2) ? { title: below(3) ? num(sc) : cond(flag(sc), num(sc), null) } : {},
		click: below(3) && sc.sets.length ? [...(below(2) ? [log(++label, num(sc))] : []), write(sc), ...(below(3) ? [] : [log(++label, num(sc)), write(sc)])] : undefined,
		hooks: hooks(sc)
	});
	/** @returns {N} */
	const tmpl = (/** @type {Sc} */ sc, /** @type {number} */ depth) => {
		// larger programs are not used, and some seeds would not end
		if (++size > 500) return text(0);
		if (sc.snips.length && below(4) === 0) {
			const [x, n] = pick(sc.snips);
			return render(x, ...Array.from({ length: n }, () => simple(sc)));
		}
		const r = depth <= 0 ? below(4) : below(16);
		if (r < 2) return below(2) ? text(num(sc)) : text({ t: pick(['a ', 'n=', '<']) }, num(sc), { t: pick(['.', ' b', '&']) }, ...(below(2) ? [flag(sc)] : []));
		if (r < 5) return el(pick(['div', 'span', 'section', 'b']), start(sc), ...(below(4) ? fragment(sc, depth - 1) : []));
		if (r < 7) return when(flag(sc), fragment(sc, depth - 1, true), below(2) ? fragment(sc, depth - 1, true) : []);
		if (r < 9) return key(below(4) === 0 && sc.lists.length ? (below(2) ? pick(sc.lists) : cond(flag(sc), array(sc), lists())) : below(2) ? num(sc) : flag(sc), ...fragment(sc, depth - 1));
		if (r < 11) return dyn(below(4) ? cond(flag(sc), { s: pick(['div', 'i']) }, pick([{ s: 'span' }, { s: '' }, null])) : { s: 'b' }, start(sc), ...fragment(sc, depth - 1));
		if (r === 11) return boundary(...fragment(sc, depth - 1, true));
		if (r < 14 && sc.lists.length) {
			const x = fresh('x');
			return each(array(sc), x, !!below(2), ...fragment({ ...sc, nums: [...sc.nums, x] }, depth - 1, true));
		}
		const free = sc.nums.filter((x) => sc.sets.includes(x));
		const bind = free.length > 0 && below(2) === 1;
		/** @type {any} */
		const pass = {};
		/** @type {[string, number][]} */
		const got = [];
		if (sc.snips.length && below(2)) {
			const [x, n] = pick(sc.snips);
			const y = fresh('t');
			pass[y] = x;
			got.push([y, n]);
		}
		const children = below(3) === 0 ? fragment(sc, depth - 1, true).filter((n) => !n.const && !n.snippet) : undefined;
		if (children && JSON.stringify(children).match(/"c\d|"s\d/)) return text({ t: 'a' });
		if (children) got.push(['children', 0]);
		const c = comp(depth - 1, below(3), bind, got);
		/** @type {any} */
		const props = {};
		c.props.forEach((p) => (props[p] = c.bindable?.includes(p) ? { bind: pick(free) } : simple(sc)));
		return use(c, props, { pass, children });
	};
	const root = comp(3, 1, false, []);
	/** @type {(number | 'flush' | 'unmount')[]} */
	const ops = [];
	for (let i = 0; i < 5; i++) {
		for (let j = 1 + below(2); j > 0; j--) ops.push(below(9));
		ops.push('flush');
	}
	ops.push('unmount');
	return { root, props: { [root.props[0]]: below(5) }, ops };
}

/** The elements at a click must exist, so clicks are numbers modulo the elements of the current DOM. */
function fit(/** @type {ReturnType<typeof random>} */ r) {
	const app = mApp(r.root, r.props);
	/** @type {(number | 'flush' | 'unmount')[]} */
	const ops = [];
	const out = () => model(input(app, ops)).client.at(-1);
	for (const o of r.ops) {
		if (typeof o !== 'number') { ops.push(o); continue; }
		const n = (out().html.match(/<[a-z]/g) ?? []).length;
		if (n > 0) ops.push(o % n);
	}
	return { ...r, ops };
}


	return { files, text, el, dyn, when, each, key, constant, snippet, recursive, html, render, boundary, use, log, set, state, derived, pre, user, mount, destroy, attach, action, add, eq, cond, list, mApp, emit, component, throwing, hydrated, random, fit, toModel, DRIVER, SPEC };
}
