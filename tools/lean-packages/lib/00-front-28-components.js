/**
 * The components of tools/lean-packages/00-front-28.js: each construct has its form for the model (the JSON of `AppY` of
 * formal/lean/SvelteSSR/Pkg00Front25.lean) and its source text. It is a small part of the constructs of 00-front-25.js, with the
 * props of the root component.
 *
 * An expression is the name of a variable, a number, a Boolean, null (undefined), { s: text }, { list: numbers }, { add: [a, b] },
 * { cat: [a, b] }, { eq: [a, b] } or { cond: [c, a, b] }.
 * @typedef {any} E
 * @typedef {string[]} Scope
 * @typedef {{ m: (sc: Scope) => any, s: string, only?: string, uses?: C[] }} Node
 * @typedef {{ props: string[], script: Node[], body: Node[], name?: string }} C
 */
export const str = (/** @type {string} */ s) => ({ s });
export const add = (/** @type {E} */ a, /** @type {E} */ b) => ({ add: [a, b] });
export const cat = (/** @type {E} */ a, /** @type {E} */ b) => ({ cat: [a, b] });
export const eq = (/** @type {E} */ a, /** @type {E} */ b) => ({ eq: [a, b] });
export const cond = (/** @type {E} */ c, /** @type {E} */ a, /** @type {E} */ b) => ({ cond: [c, a, b] });
export const list = (/** @type {number[]} */ ...xs) => ({ list: xs });

const lit = (/** @type {any} */ v) => ({ lit: { v } });
/** @param {E} e @returns {any} the value of a literal */
export const mVal = (e) =>
	e === null ? 'undef' : typeof e === 'boolean' ? { bool: { b: e } } : typeof e === 'number' ? { num: { n: e } } : e.s !== undefined ? { str: { s: e.s } } : { list: { xs: e.list } };
/** @param {Scope} sc @param {E} e @returns {any} */
function mExp(sc, e) {
	if (typeof e === 'string') {
		const i = sc.lastIndexOf(e);
		if (i < 0) throw new Error(`no variable ${e}`);
		return { var: { i } };
	}
	if (e === null || typeof e !== 'object' || e.s !== undefined || e.list) return lit(mVal(e));
	for (const k of ['add', 'cat', 'eq']) if (e[k]) return { [k]: { a: mExp(sc, e[k][0]), b: mExp(sc, e[k][1]) } };
	return { cond: { c: mExp(sc, e.cond[0]), a: mExp(sc, e.cond[1]), b: mExp(sc, e.cond[2]) } };
}
/** @param {E} e @returns {string} */
export const js = (e) =>
	e === null ? 'undefined'
	: typeof e !== 'object' ? String(e)
	: e.s !== undefined ? JSON.stringify(e.s).replaceAll('</', '<\\/')
	: e.list ? JSON.stringify(e.list)
	: e.add ? `(${js(e.add[0])} + ${js(e.add[1])})`
	: e.cat ? `\`\${${js(e.cat[0])}}\${${js(e.cat[1])}}\``
	: e.eq ? `(${js(e.eq[0])} === ${js(e.eq[1])})`
	: `(${js(e.cond[0])} ? ${js(e.cond[1])} : ${js(e.cond[2])})`;

// ---- scripts and start tags ----------------------------------------------------------------------
/** @param {string} x @param {E} e @returns {Node} */
export const state = (x, e) => ({ m: (sc) => ({ state: { e: mExp(sc, e) } }), s: `let ${x} = ${e?.list ? '$state.raw' : '$state'}(${js(e)});`, only: x });
/** @param {string} x @param {E} e @returns {Node} */
export const derived = (x, e) => ({ m: (sc) => ({ derived: { e: mExp(sc, e) } }), s: `let ${x} = $derived(${js(e)});`, only: x });
/** Logs when the script runs. @param {number} l @param {E} e @returns {Node} */
export const log = (l, e) => ({ m: (sc) => ({ log: { l, e: mExp(sc, e) } }), s: `console.log(${l}, ${js(e)});` });
/** An effect that logs. @param {number} l @param {E} e @returns {Node} */
export const user = (l, e) => ({
	m: (sc) => ({ eff: { k: 'user', l, fn: [{ log: { l: l + 1, e: mExp(sc, e) } }], td: true } }),
	s: `$effect(() => { console.log(${l}, document.querySelector('main').textContent); console.log(${l + 1}, ${js(e)}); return () => console.log(${l}, 'stop'); });`
});
/** @param {string} name @param {E} e @returns {Node} */
export const attr = (name, e) => ({ m: (sc) => ({ attr: { a: [name, mExp(sc, e)] } }), s: `${name}={${js(e)}}` });
/** An attribute whose value is text. @param {string} name @param {string} v @returns {Node} */
export const fixed = (name, v) => ({ m: () => ({ attr: { a: [name, lit({ str: { s: v } })] } }), s: `${name}="${v}"` });
/** A property that the server renders as an attribute or as content. @param {string} p @param {E} e @returns {Node} */
export const prop = (p, e) => ({ m: (sc) => ({ prop: { p, e: mExp(sc, e) } }), s: `${p}={${js(e)}}` });
/** @param {string} name @param {E} e @returns {Node} */
export const classDir = (name, e) => ({ m: (sc) => ({ attr: { a: { classDir: { name, e: mExp(sc, e) } } } }), s: `class:${name}={${js(e)}}` });
/** A click that assigns variables. @param {...[string, E]} sets @returns {Node} */
export const click = (...sets) => ({
	m: (sc) => ({ on: { type: 'click', cap: false, fn: sets.map(([x, e]) => ({ set: { x: sc.lastIndexOf(x), e: mExp(sc, e) } })) } }),
	s: `onclick={() => { ${sets.map(([x, e]) => `${x} = ${js(e)};`).join(' ')} }}`
});

// ---- template nodes ------------------------------------------------------------------------------
const esc = (/** @type {string} */ t) => t.replaceAll('&', '&amp;').replaceAll('<', '&lt;');
const src = (/** @type {Node[]} */ ns) => ns.map((n) => n.s).join('');
const uses = (/** @type {Node[]} */ ...ns) => ns.flatMap((n) => n.uses ?? []);
const fragment = (/** @type {Scope} */ sc, /** @type {Node[]} */ ns) => ns.map((n) => n.m(sc));
/** @param {any[]} parts expressions, and { t: static text } @returns {Node} */
export const text = (...parts) => ({
	m: (sc) => ({ text: { e: parts.map((p) => (p !== null && typeof p === 'object' && 't' in p ? lit({ str: { s: p.t } }) : mExp(sc, p))).reduce((a, b) => ({ cat: { a, b } })) } }),
	s: parts.map((p) => (p !== null && typeof p === 'object' && 't' in p ? esc(p.t) : `{${js(p)}}`)).join('')
});
/** @param {E} e @returns {Node} */
export const html = (e) => ({ m: (sc) => ({ html: { e: mExp(sc, e) } }), s: `{@html ${js(e)}}` });
const VOID = ['area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'source', 'track', 'wbr'];
const tag = (/** @type {string} */ name, /** @type {Node[]} */ parts, /** @type {Node[]} */ kids) =>
	`<${name}${parts.map((p) => ` ${p.s}`).join('')}${VOID.includes(name) ? ' />' : `>${src(kids)}</${name}>`}`;
/** @param {string} name @param {Node[]} parts @param {Node[]} kids @returns {Node} */
export const el = (name, parts = [], ...kids) => ({ m: (sc) => ({ el: { tag: name, parts: fragment(sc, parts), kids: fragment(sc, kids) } }), s: tag(name, parts, kids), uses: uses(...kids) });
/** `<svelte:head>`. @param {Node[]} kids @returns {Node} */
export const head = (...kids) => ({ ...el('<head>', [], ...kids), s: tag('svelte:head', [], kids) });
/** @param {any[]} parts @returns {Node} */
export const title = (...parts) => ({ m: (sc) => ({ title: { e: text(...parts).m(sc).text.e } }), s: `<title>${text(...parts).s}</title>` });
/** @param {E} e @param {Node[]} parts @param {Node[]} kids @returns {Node} */
export const dyn = (e, parts, ...kids) => ({
	m: (sc) => ({ dyn: { this: mExp(sc, e), parts: fragment([...sc, '#element'], parts), kids: fragment([...sc, '#element'], kids) } }),
	s: `<svelte:element this={${js(e)}}${parts.map((p) => ` ${p.s}`).join('')}>${src(kids)}</svelte:element>`, uses: uses(...kids)
});
/** @param {E} e @param {Node[]} a @param {Node[]} b @returns {Node} */
export const when = (e, a, b = []) => ({ m: (sc) => ({ ifb: { c: mExp(sc, e), a: fragment(sc, a), b: fragment(sc, b) } }), s: `{#if ${js(e)}}${src(a)}${b.length ? `{:else}${src(b)}` : ''}{/if}`, uses: uses(...a, ...b) });
/** @param {E} e @param {string} x @param {boolean} keyed @param {Node[]} body @returns {Node} */
export const each = (e, x, keyed, ...body) => ({ m: (sc) => ({ each: { keyed, e: mExp(sc, e), body: fragment([...sc, x], body) } }), s: `{#each ${js(e)} as ${x}${keyed ? ` (${x})` : ''}}${src(body)}{/each}`, uses: uses(...body) });
/** @param {E} e @param {Node[]} body @returns {Node} */
export const key = (e, ...body) => ({ m: (sc) => ({ key: { e: mExp(sc, e), body: fragment([...sc, '#key'], body) } }), s: `{#key ${js(e)}}${src(body)}{/key}`, uses: uses(...body) });
/** @param {Scope} sc @param {Node[]} script @returns {[any[], Scope]} */
const mScript = (sc, script) => {
	const out = [];
	for (const s of script) {
		out.push(s.m(sc));
		if (s.only) sc = [...sc, s.only];
	}
	return [out, sc];
};
/** @param {C} comp @param {Record<string, E>} props @returns {Node} */
export const use = (comp, props = {}) => ({
	uses: [comp],
	m: () => { throw new Error('see fragmentOf'); },
	get s() { return `<${comp.name}${Object.entries(props).map(([k, e]) => ` ${k}={${js(e)}}`).join('')} />`; },
	...{ comp, given: props }
});
/** `use` nodes need the names of all components, so their form for the model is made here. */
const bindUse = (/** @type {any} */ n) => {
	if (!n.comp) return n;
	return { ...n, s: n.s, m: (/** @type {Scope} */ sc) => {
		const [script, inner] = mScript([...sc.map(() => '#parent'), ...n.comp.props], n.comp.script);
		return { comp: { props: n.comp.props.map((/** @type {string} */ p) => [mExp(sc, n.given[p] ?? null), false]), script, body: fragment(inner, n.comp.body) } };
	} };
};
/** @param {string} name @param {string[]} props @param {Node[]} script @param {Node[]} body @returns {(props?: Record<string, E>) => Node} a component of the test */
export const component = (name, props, script, ...body) => {
	const c = /** @type {C} */ ({ name, props, script, body });
	return (given = {}) => bindUse(use(c, given));
};

// ---- a test --------------------------------------------------------------------------------------
/** The input of the model for the root component. @param {C} root @param {Record<string, E>} props */
export const mApp = (root, props) => {
	const [script, sc] = mScript(root.props, root.script);
	return { props: root.props.map((p) => mVal(props[p] ?? null)), script, body: fragment(sc, root.body), fuel: 0 };
};
/** The props as they are passed. @param {Record<string, E>} props */
export const jsProps = (props) => Object.fromEntries(Object.entries(props).map(([k, e]) => [k, e?.s ?? e?.list ?? e]));

/** The files of a component, by name. @param {C} root @param {string} file @param {string} mark @returns {Map<string, string>} */
export function sources(root, file, mark) {
	/** @type {Map<string, string>} */
	const files = new Map();
	const write = (/** @type {C} */ c, /** @type {string} */ name, extra = '') => {
		const inner = [...new Set(uses(...c.body))];
		const lines = [
			...(extra ? ["import { unmount } from 'svelte';"] : []), ...inner.map((x) => `import ${x.name} from './${x.name}.svelte';`),
			...(c.props.length ? [`let { ${c.props.join(', ')} } = $props();`] : []), ...c.script.map((s) => s.s), ...(extra ? [extra] : [])
		];
		files.set(name, `<!-- ${mark} -->\n<svelte:options runes />\n${lines.length ? `\n<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n` : ''}\n${src(c.body)}\n`);
		for (const x of inner) write(x, `${x.name}.svelte`);
	};
	write(root, file, 'export function stop(app) { unmount(app); }');
	return files;
}
