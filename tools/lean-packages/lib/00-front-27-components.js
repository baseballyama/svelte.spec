/**
 * Components of the joined language of package 00-front-27 (formal/lean/SvelteSSR/Pkg00Front27Lang.lean): each node, part of a
 * start tag, statement and action has its form for the model and its source text. The constructs are those of
 * tools/lean-packages/00-front-25.js and tools/lean-packages/00-front-26.js.
 */

// ---- expressions ---------------------------------------------------------------------------------
/**
 * An expression: the name of a variable, a number, a Boolean, null (undefined), { s: text }, { list: numbers }, { add: [a, b] },
 * { cat: [a, b] }, { eq: [a, b] }, { cond: [c, a, b] }, { ref: x } (the name of the element in the variable x of a bind:this), or
 * { prom: n } (the promise number n), { throw: e } (a call that throws an error with the value e), or in a handler { fld: field } (a field of the event `e`, or in the setter of a binding its parameter `v`).
 * @typedef {any} E
 * A scope: the names of its variables and of its snippets, by number.
 * @typedef {{ vars: string[], snips: string[] }} Scope
 * A template node, a part of a start tag, a statement or an action: its form for the model in a scope, and its source text.
 * @typedef {{ m: (sc: Scope) => any, s: string, bind?: boolean, only?: string, wrap?: (sc: Scope, rest: Node[]) => any, first?: boolean, comp?: C, uses?: C[] }} Node
 * A component.
 * @typedef {{ props: string[], bindable?: string[], script: Node[], body: Node[], name?: string }} C
 */
const str = (/** @type {string} */ s) => ({ s });
const add = (/** @type {E} */ a, /** @type {E} */ b) => ({ add: [a, b] });
const cat = (/** @type {E} */ a, /** @type {E} */ b) => ({ cat: [a, b] });
const eq = (/** @type {E} */ a, /** @type {E} */ b) => ({ eq: [a, b] });
const cond = (/** @type {E} */ c, /** @type {E} */ a, /** @type {E} */ b) => ({ cond: [c, a, b] });
const prom = (/** @type {number} */ n) => ({ prom: n });
/** An expression that throws. */
const boom = (/** @type {E} */ e) => ({ throw: e });
const not = (/** @type {E} */ e) => cond(e, false, true);
const list = (/** @type {number[]} */ ...xs) => ({ list: xs });
const ref = (/** @type {string} */ x) => ({ ref: x });
const F = {
	type: { fld: 'type' }, prevented: { fld: 'prevented' }, target: { fld: 'target' }, current: { fld: 'current' }, own: { fld: { value: { own: true } } },
	value: { fld: { value: { own: false } } }, number: { fld: 'number' }, checked: { fld: 'checked' }, group: { fld: 'group' }
};
/** @param {Scope} sc @param {string} x */
const index = (sc, x) => {
	const i = sc.vars.lastIndexOf(x);
	if (i < 0) throw new Error(`no variable ${x}`);
	return i;
};
const more = (/** @type {Scope} */ sc, /** @type {string[]} */ ...xs) => ({ ...sc, vars: [...sc.vars, ...xs] });
const lit = (/** @type {any} */ v) => ({ lit: { v } });
/** @param {Scope} sc @param {E} e @returns {any} */
function mExp(sc, e) {
	if (e === null) return lit('undef');
	if (typeof e === 'boolean') return lit({ bool: { b: e } });
	if (typeof e === 'number') return lit({ num: { n: e } });
	if (typeof e === 'string') return { var: { i: index(sc, e) } };
	if (e.ref) return mExp(sc, e.ref);
	if (e.fld) return e;
	if (e.prom !== undefined) return lit({ prom: { n: e.prom } });
	if (e.throw !== undefined) return { un: { f: 'throw', e: mExp(sc, e.throw) } };
	if (e.s !== undefined) return lit({ str: { s: e.s } });
	if (e.list) return lit({ list: { xs: e.list } });
	for (const k of ['add', 'cat', 'eq']) if (e[k]) return { [k]: { a: mExp(sc, e[k][0]), b: mExp(sc, e[k][1]) } };
	return { cond: { c: mExp(sc, e.cond[0]), a: mExp(sc, e.cond[1]), b: mExp(sc, e.cond[2]) } };
}
/** @type {Record<string, string>} */
const FIELDS = { type: 'e.type', prevented: 'e.defaultPrevented', target: 'nameOf(e.target)', current: 'nameOf(e.currentTarget)', number: 'Number(e.currentTarget.value)', checked: 'e.currentTarget.checked' };
/** @param {E} e @param {boolean} [setter] @returns {string} */
const js = (e, setter = false) =>
	e === null ? 'undefined'
	: typeof e === 'string' && /^err\d/.test(e) ? `${e}.v`
	: typeof e !== 'object' ? String(e)
	: e.prom !== undefined ? `prom(${e.prom})`
	: e.throw !== undefined ? `fail(${js(e.throw, setter)})`
	: e.ref ? `${e.ref}?.localName`
	: e.fld ? (setter ? 'v' : (FIELDS[e.fld] ?? (e.fld.value.own ? 'e.currentTarget.value' : 'e.target.value')))
	: e.s !== undefined ? JSON.stringify(e.s)
	: e.list ? JSON.stringify(e.list)
	: e.add ? `(${js(e.add[0], setter)} + ${js(e.add[1], setter)})`
	: e.cat ? `\`\${${js(e.cat[0], setter)}}\${${js(e.cat[1], setter)}}\``
	: e.eq ? `(${js(e.eq[0], setter)} === ${js(e.eq[1], setter)})`
	: `(${js(e.cond[0], setter)} ? ${js(e.cond[1], setter)} : ${js(e.cond[2], setter)})`;

// ---- statements ----------------------------------------------------------------------------------
/** A statement of a handler or an effect: { log: label, e }, { set: name, e }, 'stop', 'stopNow', 'prevent', { fail: number }, { reset: name } (a call of the reset function of a boundary) or { when: c, a, b }. @typedef {any} A */
const log = (/** @type {number} */ l, /** @type {E} */ e) => ({ log: l, e });
const set = (/** @type {string} */ x, /** @type {E} */ e) => ({ set: x, e });
const inc = (/** @type {string} */ x) => set(x, add(x, 1));
const fail = (/** @type {number} */ l) => ({ fail: l });
const reset = (/** @type {string} */ x) => ({ reset: x });
const iff = (/** @type {E} */ c, /** @type {A[]} */ a, /** @type {A[]} */ b = []) => ({ when: c, a, b });
/** @param {Scope} sc @returns {(a: A) => any} */
const mAct = (sc) => (a) =>
	typeof a === 'string' ? a
	: a.reset ? { set: { x: index(sc, a.reset), e: mExp(sc, 1) } }
	: a.set ? { set: { x: index(sc, a.set), e: mExp(sc, a.e) } }
	: a.fail !== undefined ? { fail: { l: a.fail } }
	: a.when !== undefined ? { ite: { c: mExp(sc, a.when), a: a.a.map(mAct(sc)), b: a.b.map(mAct(sc)) } }
	: { log: { l: a.log, e: mExp(sc, a.e) } };
/** @type {Record<string, string>} */
const METHODS = { stop: 'e.stopPropagation();', stopNow: 'e.stopImmediatePropagation();', prevent: 'e.preventDefault();' };
/** @param {'handler' | 'setter' | 'effect'} at @returns {(a: A) => string} */
const jsAct = (at) => (a) =>
	typeof a === 'string' ? METHODS[a]
	: a.reset ? `${a.reset}();`
	: a.set ? `${a.set} = ${at === 'effect' && typeof a.e !== 'number' ? `untrack(() => ${js(a.e)})` : js(a.e, at === 'setter')};`
	: a.fail !== undefined ? `fail(${a.fail});`
	: a.when !== undefined ? `if (${js(a.when, at === 'setter')}) { ${a.a.map(jsAct(at)).join(' ')} }${a.b.length ? ` else { ${a.b.map(jsAct(at)).join(' ')} }` : ''}`
	: `console.log(${a.log}, ${js(a.e, at === 'setter')});`;
const jsHandler = (/** @type {A[]} */ fn) => `(e) => { ${fn.map(jsAct('handler')).join(' ')} }`;
const seen = `document.querySelector('main').textContent`;
/** The function of an effect, an attachment or an action. @param {number} l @param {A[]} fn @param {boolean} td @param {boolean} dom */
const jsFn = (l, fn, td, dom) => `() => { ${[`console.log(${l}, ${dom ? seen : `'pre'`});`, ...fn.map(jsAct('effect')), ...(td ? [`return () => console.log(${l}, 'stop');`] : [])].join(' ')} }`;

/** @param {string} x @param {E} e @returns {Node} */
const state = (x, e) => ({ m: (sc) => ({ state: { e: mExp(sc, e) } }), s: `let ${x} = ${e?.list ? '$state.raw' : '$state'}(${js(e)});`, only: x });
/** @param {string} x @param {E} e @returns {Node} */
const derived = (x, e) => ({ m: (sc) => ({ derived: { e: mExp(sc, e) } }), s: `let ${x} = $derived(${js(e)});`, only: x });
/** An effect. One whose function throws has no teardown function. @param {'user' | 'pre' | 'mount' | 'destroy'} k @returns {(l: number, ...fn: A[]) => Node} */
const effect = (k) => (l, ...fn) => {
	const td = k !== 'destroy' && !JSON.stringify(fn).includes('"throw"');
	return {
		m: (sc) => ({ eff: { k, l, fn: fn.map(mAct(sc)), td } }),
		s: k === 'destroy' ? `onDestroy(() => console.log(${l}, 'stop'));` : `${{ user: '$effect', pre: '$effect.pre', mount: 'onMount' }[k]}(${jsFn(l, fn, td, k !== 'pre')});`
	};
};
const user = effect('user'), pre = effect('pre'), mount = effect('mount'), destroy = effect('destroy');
/** `console.log(l, e)` in the script. @param {number} l @param {E} e @returns {Node} */
const says = (l, e) => ({ m: (sc) => ({ log: { l, e: mExp(sc, e) } }), s: `console.log(${l}, ${js(e)});` });

// ---- parts of a start tag ------------------------------------------------------------------------
const attr = (/** @type {string} */ name, /** @type {E} */ e) => /** @type {Node} */ ({ m: (sc) => ({ attr: { a: [name, mExp(sc, e)] } }), s: `${name}={${js(e)}}` });
/** An attribute whose value is text. */
const fixed = (/** @type {string} */ name, /** @type {string} */ v) => /** @type {Node} */ ({ m: () => ({ attr: { a: [name, lit({ str: { s: v } })] } }), s: `${name}="${v}"` });
const conv = (/** @type {string} */ c, /** @type {E} */ e) => /** @type {Node} */ ({ m: (sc) => ({ conv: { c, e: mExp(sc, e) } }), s: `${c}={${js(e)}}` });
const prop = (/** @type {string} */ p, /** @type {E} */ e) => /** @type {Node} */ ({ m: (sc) => ({ prop: { p, e: mExp(sc, e) } }), s: `${p}={${js(e)}}` });
/** @param {any} x an item { v: e }, { key, e } or { arr: items } of a class value @returns {(sc: Scope) => any} */
const mItem = (x) => (sc) => ('v' in x ? { val: { e: mExp(sc, x.v) } } : 'key' in x ? { key: { k: x.key, e: mExp(sc, x.e) } } : { arr: { xs: x.arr.map((/** @type {any} */ y) => mItem(y)(sc)) } });
/** @param {any[]} xs @returns {string} */
const jsItems = (xs) =>
	xs.length && xs.every((x) => 'key' in x) ? `{ ${xs.map((x) => `${JSON.stringify(x.key)}: ${js(x.e)}`).join(', ')} }`
	: `[${xs.map((x) => ('v' in x ? js(x.v) : 'key' in x ? `{ ${JSON.stringify(x.key)}: ${js(x.e)} }` : jsItems(x.arr))).join(', ')}]`;
/** The class value number `o` of a table. @param {E} o @param {any[][]} table @returns {Node} */
const clsVar = (o, ...table) => ({ m: (sc) => ({ clsVar: { table: table.map((xs) => xs.map((x) => mItem(x)(sc))), o: mExp(sc, o) } }), s: `class={[${table.map(jsItems).join(', ')}][${js(o)}]}` });
/** The spread object number `o` of a table. @param {E} o @param {Record<string, E>[]} table @returns {Node} */
const spreadVar = (o, ...table) => ({
	m: (sc) => ({ spreadVar: { table: table.map((ps) => Object.entries(ps).map(([k, e]) => [k, mExp(sc, e)])), o: mExp(sc, o) } }),
	s: `{...[${table.map((ps) => `{ ${Object.entries(ps).map(([k, e]) => `${JSON.stringify(k)}: ${js(e)}`).join(', ')} }`).join(', ')}][${js(o)}]}`
});
const classDir = (/** @type {string} */ name, /** @type {E} */ e) => /** @type {Node} */ ({ m: (sc) => ({ attr: { a: { classDir: { name, e: mExp(sc, e) } } } }), s: `class:${name}={${js(e)}}` });
/** What each kind of binding is called in a template, and the field of the event that its setter gets. @type {Record<string, [string, any]>} */
const BINDS = { value: ['value', F.own], number: ['value', F.number], checked: ['checked', F.checked], box: ['group', F.group], open: ['open', F.checked], muted: ['muted', F.checked], radio: ['group', F.number] };
/** `bind:...={x}`. @param {string} kind @param {string} x @param {E} [v] the value of a radio button @returns {Node} */
const bind = (kind, x, v) => ({ ...accessors(kind, x, [set(x, BINDS[kind][1])], v), s: `bind:${BINDS[kind][0]}={${x}}` });
/** A function binding. @param {string} kind @param {E} get @param {A[]} put @param {E} [v] @returns {Node} */
const accessors = (kind, get, put, v) => ({
	bind: true,
	m: (sc) => ({ bind: { b: kind === 'radio' ? { radio: { v: mExp(sc, v) } } : kind, get: mExp(sc, get), put: put.map(mAct(sc)) } }),
	s: `bind:${BINDS[kind][0]}={() => ${js(get)}, (v) => { ${put.map(jsAct('setter')).join(' ')} }}`
});
/** `bind:this={x}` of an element with the name `name`. @param {string} x @param {string} name @returns {Node} */
const self = (x, name) => ({ m: (sc) => ({ ref: { x: index(sc, x), name } }), s: `bind:this={${x}}` });
/** @param {string} type @param {A[]} fn @returns {Node} */
const on = (type, ...fn) => ({ m: (sc) => ({ on: { type, cap: false, fn: fn.map(mAct(sc)) } }), s: `on${type}={${jsHandler(fn)}}` });
/** @param {string} type @param {A[]} fn @returns {Node} */
const capture = (type, ...fn) => ({ m: (sc) => ({ on: { type, cap: true, fn: fn.map(mAct(sc)) } }), s: `on${type}capture={${jsHandler(fn)}}` });
/** A handler that is an expression. @param {string} type @param {E} c @param {A[]} a @param {A[]} [b] @returns {Node} */
const onIf = (type, c, a, b) => ({ m: (sc) => ({ on: { type, cap: false, fn: [mAct(sc)(iff(c, a, b))] } }), s: `on${type}={${js(c)} ? ${jsHandler(a)} : ${b ? jsHandler(b) : 'undefined'}}` });
/** A handler in a spread attribute. @param {string} type @param {boolean} cap @param {E} c @param {A[]} fn @returns {Node} */
const spreadOn = (type, cap, c, ...fn) => ({ m: (sc) => ({ spreadOn: { type, cap, c: mExp(sc, c), fn: fn.map(mAct(sc)) } }), s: `{...{ on${type}${cap ? 'capture' : ''}: ${js(c)} ? ${jsHandler(fn)} : undefined }}` });
/** @typedef {{ l: number, fn: A[] }} H */
const throws = (/** @type {A[]} */ fn) => JSON.stringify(fn).includes('"throw"');
const mHook = (/** @type {Scope} */ sc, /** @type {H} */ h, use = false) => ({ use, l: h.l, fn: h.fn.map(mAct(sc)), td: !throws(h.fn) });
const jsHook = (/** @type {H} */ h) => jsFn(h.l, h.fn, !throws(h.fn), true);
const f = (/** @type {number} */ l, /** @type {A[]} */ ...fn) => ({ l, fn });
const attach = (/** @type {H} */ h) => /** @type {Node} */ ({ m: (sc) => ({ hook: { h: mHook(sc, h) } }), s: `{@attach ${jsHook(h)}}` });
const action = (/** @type {H} */ h) => /** @type {Node} */ ({ m: (sc) => ({ hook: { h: mHook(sc, h, true) } }), s: `use:act={${jsHook(h)}}` });
/** An action whose `update` logs `l`. @param {number} l @param {E} e @returns {Node} */
const updated = (l, e) => ({ m: (sc) => ({ updated: { l, e: mExp(sc, e) } }), s: `use:watch${l}={${js(e)}}` });
/** Each of the two functions stays the same for all evaluations; they read only variables of the component. @param {E} c @param {H} a @param {H} b @returns {Node} */
const attachIf = (c, a, b) => ({ m: (sc) => ({ attachIf: { c: mExp(sc, c), a: mHook(sc, a), b: mHook(sc, b) } }), s: `{@attach ${js(c)} ? keep(${a.l}, ${jsHook(a)}) : keep(${b.l}, ${jsHook(b)})}` });
/** `{@attach f(e)}`, where `f` gives one function for each value of `e`. @param {E} e @param {H} h @returns {Node} */
const attachKey = (e, h) => ({ m: (sc) => ({ attachKey: { e: mExp(sc, e), h: mHook(sc, h) } }), s: `{@attach ((v) => keep(\`${h.l} \${v}\`, ${jsHook(h)}))(${js(e)})}` });

// ---- template nodes ------------------------------------------------------------------------------
const esc = (/** @type {string} */ t) => t.replaceAll('&', '&amp;').replaceAll('<', '&lt;');
const src = (/** @type {Node[]} */ ns) => ns.map((n) => n.s).join('');
const uses = (/** @type {Node[]} */ ...ns) => ns.flatMap((n) => [...(n.comp ? [n.comp] : []), ...(n.uses ?? [])]);
/** @param {any[]} parts expressions, and { t: static text } @returns {Node} */
const text = (...parts) => ({
	m: (sc) => ({ text: { e: parts.map((p) => (p !== null && typeof p === 'object' && 't' in p ? lit({ str: { s: p.t } }) : mExp(sc, p))).reduce((a, b) => ({ cat: { a, b } })) } }),
	s: parts.map((p) => (p !== null && typeof p === 'object' && 't' in p ? esc(p.t) : `{${js(p)}}`)).join('')
});
/** @param {E} e @returns {Node} */
const html = (e) => ({ m: (sc) => ({ html: { e: mExp(sc, e) } }), s: `{@html ${js(e)}}` });
const VOID = ['br', 'hr', 'img', 'input', 'meta', 'link', 'wbr'];
const tag = (/** @type {string} */ name, /** @type {Node[]} */ parts, /** @type {Node[]} */ kids) =>
	`<${name}${parts.map((p) => ` ${p.s}`).join('')}${VOID.includes(name) ? ' />' : `>${src(kids)}</${name}>`}`;
/** @param {string} name @param {Node[]} parts @param {Node[]} kids @returns {Node} */
const el = (name, parts = [], ...kids) => ({ m: (sc) => ({ el: { tag: name, parts: parts.map((p) => p.m(sc)), kids: fragment(sc, kids) } }), s: tag(name, parts, kids), uses: uses(...kids) });
/** @param {string} name @param {Node[]} parts @param {Node[]} kids @returns {Node} */
const special = (name, parts = [], ...kids) => ({ ...el(`<${name}>`, parts, ...kids), s: tag(`svelte:${name}`, parts, kids) });
/** @param {E} e @returns {Node} */
const title = (e) => ({ m: (sc) => ({ title: { e: mExp(sc, e) } }), s: `<title>{${js(e)}}</title>` });
/** @param {E} e @param {Node[]} parts @param {Node[]} kids @returns {Node} */
const dyn = (e, parts, ...kids) => ({
	m: (sc) => ({ dyn: { this: mExp(sc, e), parts: parts.map((p) => p.m(more(sc, '#element'))), kids: fragment(more(sc, '#element'), kids) } }),
	s: `<svelte:element this={${js(e)}}${parts.map((p) => ` ${p.s}`).join('')}>${src(kids)}</svelte:element>`, uses: uses(...kids)
});
/** @param {E} e @param {Node[]} a @param {Node[]} b @returns {Node} */
const when = (e, a, b = []) => ({ m: (sc) => ({ ifb: { c: mExp(sc, e), a: fragment(sc, a), b: fragment(sc, b) } }), s: `{#if ${js(e)}}${src(a)}${b.length ? `{:else}${src(b)}` : ''}{/if}`, uses: uses(...a, ...b) });
/** @param {E} e @param {string} x @param {Node[]} body @returns {Node} a keyed each block */
const each = (e, x, ...body) => ({ m: (sc) => ({ each: { keyed: true, e: mExp(sc, e), body: fragment(more(sc, x), body) } }), s: `{#each ${js(e)} as ${x} (${x})}${src(body)}{/each}`, uses: uses(...body) });
/** @param {E} e @param {string} x @param {Node[]} body @returns {Node} an each block without keys */
const eachOf = (e, x, ...body) => ({ m: (sc) => ({ each: { keyed: false, e: mExp(sc, e), body: fragment(more(sc, x), body) } }), s: `{#each ${js(e)} as ${x}}${src(body)}{/each}`, uses: uses(...body) });
/** `{@const x = e}`. @param {string} x @param {E} e @returns {Node} */
const constant = (x, e) => ({ m: () => null, wrap: (sc, rest) => ({ const: { e: mExp(sc, e), rest: fragment(more(sc, x), rest) } }), first: true, s: `{@const ${x} = ${js(e)}}` });
/**
 * An await block; `pend` is null if there is no pending clause. @param {E} e @param {Node[] | null} pend
 * @param {[string, Node[]] | null} [then] @param {[string, Node[]] | null} [caught] @returns {Node}
 */
const waits = (e, pend, then = null, caught = null) => ({
	m: (sc) => ({ await: { e: mExp(sc, e), pend: fragment(sc, pend ?? []), tn: then ? fragment(more(sc, then[0]), then[1]) : [], ct: caught ? fragment(more(sc, caught[0]), caught[1]) : [], has: !!caught } }),
	s: pend ? `{#await ${js(e)}}${src(pend)}${then ? `{:then ${then[0]}}${src(then[1])}` : ''}${caught ? `{:catch ${caught[0]}}${src(caught[1])}` : ''}{/await}`
		: then ? `{#await ${js(e)} then ${then[0]}}${src(then[1])}${caught ? `{:catch ${caught[0]}}${src(caught[1])}` : ''}{/await}`
		: `{#await ${js(e)} catch ${/** @type {any} */ (caught)[0]}}${src(/** @type {any} */ (caught)[1])}{/await}`,
	uses: uses(...(pend ?? []), ...(then?.[1] ?? []), ...(caught?.[1] ?? []))
});
/** A boundary. @param {{ onerror?: [string, A[]], failed?: [string, string, Node[]], pending?: Node[] }} o @param {Node[]} kids @returns {Node} */
const boundary = ({ onerror, failed, pending }, ...kids) => ({
	m: (sc) => ({ boundary: {
		kids: fragment(sc, kids), onerror: onerror ? onerror[1].map(mAct(more(sc, onerror[0]))) : null,
		hasF: !!failed, failed: failed ? fragment(more(sc, failed[0], failed[1]), failed[2]) : [], hasP: !!pending, pending: fragment(sc, pending ?? [])
	} }),
	s: `<svelte:boundary${onerror ? ` onerror={(${onerror[0]}) => { ${onerror[1].map(jsAct('setter')).join(' ')} }}` : ''}>${pending ? `{#snippet pending()}${src(pending)}{/snippet}` : ''}${failed ? `{#snippet failed(${failed[0]}, ${failed[1]})}${src(failed[2])}{/snippet}` : ''}${src(kids)}</svelte:boundary>`,
	uses: uses(...kids, ...(failed?.[2] ?? []), ...(pending ?? []))
});
/** @param {E} e @param {Node[]} body @returns {Node} */
const key = (e, ...body) => ({ m: (sc) => ({ key: { e: mExp(sc, e), body: fragment(more(sc, '#key'), body) } }), s: `{#key ${js(e)}}${src(body)}{/key}`, uses: uses(...body) });
const own = (/** @type {Scope} */ sc, /** @type {string} */ x) => ({ ...sc, snips: [...sc.snips, x] });
/** @param {string} x @param {string[]} params @param {Node[]} body @returns {Node} */
const snippet = (x, params, ...body) => ({
	m: () => null, wrap: (sc, rest) => ({ snippet: { n: params.length, body: fragment(more(sc, ...params), body), rest: fragment(own(sc, x), rest) } }),
	s: `{#snippet ${x}(${params.join(', ')})}${src(body)}{/snippet}`, uses: uses(...body)
});
/** Two snippets with the same parameters that render each other. @param {string} x @param {string} y @param {string[]} params @param {Node[]} a @param {Node[]} b @returns {Node} */
const two = (x, y, params, a, b) => ({
	m: () => null,
	wrap: (sc, rest) => {
		const inner = more(own(sc, `${x} ${y}`), ...params, '#first');
		return { two: { n: params.length, a: fragment(inner, a), b: fragment(inner, b), rest: fragment(own(sc, `${x} ${y}`), rest) } };
	},
	s: `{#snippet ${x}(${params.join(', ')})}${src(a)}{/snippet}{#snippet ${y}(${params.join(', ')})}${src(b)}{/snippet}`, uses: uses(...a, ...b)
});
/** @param {string} x @param {E[]} args @returns {Node} */
const render = (x, ...args) => ({
	m: (sc) => {
		const i = sc.snips.findLastIndex((y) => y.split(' ').includes(x));
		if (i < 0) throw new Error(`no snippet ${x}`);
		const [first, second] = sc.snips[i].split(' ');
		return second ? { renderTwo: { i, first: first === x, n: args.length, args: args.map((e) => mExp(sc, e)) } } : { render: { i, args: args.map((e) => mExp(sc, e)) } };
	},
	s: `{@render ${x}(${args.map((e) => js(e)).join(', ')})}`
});
/** `{@render (c ? x : y)(args)}`. @param {E} c @param {string} x @param {string} y @param {E[]} args @returns {Node} */
const pick = (c, x, y, ...args) => ({ m: (sc) => ({ pick: { c: mExp(sc, c), i: sc.snips.lastIndexOf(x), j: sc.snips.lastIndexOf(y), args: args.map((e) => mExp(sc, e)) } }), s: `{@render (${js(c)} ? ${x} : ${y})(${args.map((e) => js(e)).join(', ')})}` });
/** @param {Scope} sc @param {Node[]} script @returns {[any[], Scope]} */
const mScript = (sc, script) => {
	const out = [];
	for (const s of script) {
		out.push(s.m(sc));
		if (s.only) sc = more(sc, s.only);
	}
	return [out, sc];
};
/** The number of components of the test that is made now, for their names. */
const count = { components: 0 };
/** @param {C} comp @param {Record<string, E | { bind: string }>} props @returns {Node} */
const use = (comp, props = {}) => ({
	comp,
	m: (sc) => {
		const [script, inner] = mScript({ vars: [...sc.vars.map(() => '#parent'), ...comp.props], snips: sc.snips.map(() => '') }, comp.script);
		return { comp: { props: comp.props.map((p) => { const e = /** @type {any} */ (props[p] ?? null); return e?.bind ? [mExp(sc, e.bind), true] : [mExp(sc, e), false]; }), script, body: fragment(inner, comp.body) } };
	},
	s: `<${(comp.name ??= `C${++count.components}`)}${Object.entries(props).map(([k, e]) => (/** @type {any} */ (e)?.bind ? ` bind:${k}={${/** @type {any} */ (e).bind}}` : ` ${k}={${js(e)}}`)).join('')} />`
});
/** @param {Scope} sc @param {Node[]} ns @returns {any[]} */
function fragment(sc, ns) {
	// the const tags come first, then the snippet blocks, each with the rest as its content
	const i = ns.findIndex((n) => n.first);
	const j = i >= 0 ? i : ns.findIndex((n) => n.wrap);
	if (j < 0) return ns.map((n) => n.m(sc));
	return [/** @type {any} */ (ns[j]).wrap(sc, ns.filter((_, k) => k !== j))];
}
/** How deep a snippet can render itself. */
const FUEL = 6;
/** @param {C} root */
const mApp = (root) => {
	const [script, sc] = mScript({ vars: [], snips: [] }, root.script);
	return { props: [], script, body: fragment(sc, root.body), fuel: FUEL };
};

// ---- files ---------------------------------------------------------------------------------------
/** For components with a details element: it dispatches `toggle` itself, in a later task and also when it has been removed. The handlers see only the
    events of the test. */
const TOGGLES = `
	if (typeof document === 'undefined') return;
	const proto = Object.getPrototypeOf(document.createElement('details')), listen = Object.getPrototypeOf(proto).addEventListener;
	proto.addEventListener = function (type, f, options) {
		listen.call(this, type, type === 'toggle' ? (e) => e.isTrusted || f.call(this, e) : f, options);
	};`;
/** The promises and the exceptions of the components. @param {string} mark @param {boolean} details */
const promises = (mark, details) => `// ${mark}
/** @type {Record<number, { promise: Promise<any>, resolve: (v: any) => void, reject: (v: any) => void }>} */
let all = {};
export const start = () => {
	all = {};${details ? TOGGLES : ''}
};
const get = (n) => {
	if (!all[n]) {
		all[n] = Promise.withResolvers();
		all[n].promise.catch(() => {});
	}
	return all[n];
};
export const prom = (n) => get(n).promise;
const error = (v) => Object.assign(new Error('boom'), { code: \`boom_\${v}\`, v });
export const fail = (v) => { throw error(v); };
export const settle = (n, ok, v) => (ok ? get(n).resolve(v) : get(n).reject(error(v)));
`;
/** Write the files of a component. @param {Map<string, string>} files @param {string} mark @param {string} dir @param {C} root @param {string} [top] the file of the root */
function emit(files, mark, dir, root, top = 'main.svelte') {
	const write = (/** @type {C} */ c, /** @type {string} */ file, extra = '') => {
		const body = src(c.body);
		const script = c.script.map((s) => s.s);
		const code = script.join('\n') + extra + body;
		const api = ['onMount', 'onDestroy', 'untrack', 'unmount'].filter((x) => code.includes(`${x}(`));
		const watch = [...new Set(code.match(/use:watch\d+/g) ?? [])].map((x) => x.slice(4));
		const inner = [...new Set(uses(...c.body))];
		const helpers = ['prom', 'fail', 'settle'].filter((x) => code.includes(`${x}(`));
		const lines = [
			...(api.length ? [`import { ${api.join(', ')} } from 'svelte';`] : []),
			...inner.map((x) => `import ${x.name} from './${x.name}.svelte';`),
			...(helpers.length || c === root ? [`import { ${[...helpers, ...(c === root ? ['start'] : [])].join(', ')} } from './p.js';`] : []),
			...(c === root ? ['start();'] : []),
			...(c.props.length ? [`let { ${c.props.map((p) => (c.bindable?.includes(p) ? `${p} = $bindable()` : p)).join(', ')} } = $props();`] : []),
			...(body.includes('use:act') ? ['const act = (_, run) => ({ destroy: run() });'] : []),
			...watch.map((x) => `const ${x} = () => ({ update: (v) => console.log(${x.slice(5)}, v) });`),
			...(body.includes('nameOf(') ? ["const nameOf = (n) => (n === window ? '<window>' : n === document ? '<document>' : n === document.body ? '<body>' : n.localName);"] : []),
			...(body.includes('keep(') ? ['const kept = {}, keep = (l, f) => (kept[l] ??= f);'] : []),
			...script,
			...(extra ? [extra] : [])
		];
		files.set(`${dir}/${file}`, `<!-- ${mark} -->\n<svelte:options runes />\n\n<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n${body}\n`);
		for (const x of inner) write(x, `${x.name}.svelte`);
	};
	write(root, top, 'export function stop(app) { unmount(app); }\n\texport function settles(n, ok, v) { settle(n, ok, v); }');
	files.set(`${dir}/p.js`, promises(mark, [...files].some(([f, t]) => f.startsWith(`${dir}/`) && t.includes('<details'))));
}

export {
	str, add, cat, eq, cond, prom, boom, not, list, ref, F, index, more, lit, mExp, js, log, set, inc, fail, reset, iff, mAct, jsAct, jsHandler, seen, jsFn, state, derived, effect, user, says, attr, fixed, conv, prop, mItem, jsItems, clsVar, spreadVar, classDir, BINDS, bind, accessors, self, on, capture, onIf, spreadOn, throws, mHook, jsHook, f, attach, action, updated, attachIf, attachKey, esc, src, uses, text, html, el, special, title, dyn, when, each, eachOf, constant, waits, boundary, key, snippet, two, render, pick, mScript, count, use, fragment, FUEL, mApp, pre, mount, destroy, emit
};
