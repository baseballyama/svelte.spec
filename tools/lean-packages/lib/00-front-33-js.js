/**
 * JavaScript of the generated tests of tools/lean-packages/00-front-33.js, as input of `svelte-model js-values`: a script is parsed, its
 * names are resolved, and it becomes an expression of the Lean type `Ex` (formal/lean/SvelteReactivity/Pkg00Front30Js.lean).
 *
 * This is the translator of package 00-front-30 (lib/00-front-30-js.js) with the parts of the language that package 00-front-33 adds: names that are used
 * before their declaration, classes with a parent, accessors, static and private members, iterators, labels, `break`, `continue`, `finally`,
 * assignments to deriveds, and `Map` and `Set` as programs of the language. A program with something else throws an error here.
 */
import { parse } from 'acorn';

/** The methods of arrays, as ECMA-262 23.1.3 has them; `this` is the array or its proxy. */
const LIB = {
	push: `function (...xs) { let n = this.length; for (let j = 0; j < xs.length; j++) { this[n] = xs[j]; n = n + 1; } this.length = n; return n; }`,
	pop: `function () { const n = this.length; if (n === 0) { this.length = 0; return undefined; } const v = this[n - 1]; delete this[n - 1]; this.length = n - 1; return v; }`,
	shift: `function () { const n = this.length; if (n === 0) { this.length = 0; return undefined; } const v = this[0];
		for (let k = 1; k < n; k++) { if (k in this) this[k - 1] = this[k]; else delete this[k - 1]; } delete this[n - 1]; this.length = n - 1; return v; }`,
	unshift: `function (...xs) { const n = this.length; const m = xs.length; if (m > 0) { for (let k = n; k > 0; k--) { if ((k - 1) in this) this[k + m - 1] = this[k - 1]; else delete this[k + m - 1]; }
		for (let j = 0; j < m; j++) this[j] = xs[j]; } this.length = n + m; return n + m; }`,
	map: `function (f) { const n = this.length; const r = []; r.length = n; for (let k = 0; k < n; k++) { if (k in this) r[k] = f(this[k], k, this); } return r; }`,
	filter: `function (f) { const n = this.length; const r = []; let m = 0; for (let k = 0; k < n; k++) { if (k in this) { const v = this[k]; if (f(v, k, this)) { r[m] = v; m = m + 1; } } } return r; }`,
	forEach: `function (f) { const n = this.length; for (let k = 0; k < n; k++) { if (k in this) f(this[k], k, this); } }`,
	reduce: `function (f, a) { const n = this.length; let r = a; for (let k = 0; k < n; k++) { if (k in this) r = f(r, this[k], k, this); } return r; }`,
	find: `function (f) { const n = this.length; for (let k = 0; k < n; k++) { const v = this[k]; if (f(v, k, this)) return v; } return undefined; }`,
	some: `function (f) { const n = this.length; for (let k = 0; k < n; k++) { if (k in this) { if (f(this[k], k, this)) return true; } } return false; }`,
	slice: `function (s, e) { const n = this.length; const r = []; let m = 0; const at = (x) => (x < 0 ? (n + x > 0 ? n + x : 0) : x > n ? n : x); const z = at(e ?? n); for (let k = at(s ?? 0); k < z; k++) { if (k in this) r[m] = this[k]; m = m + 1; } r.length = m; return r; }`,
	concat: `function (...xs) { const r = []; let m = 0; const add = (o) => { const n = o.length; for (let k = 0; k < n; k++) { if (k in o) r[m] = o[k]; m = m + 1; } }; add(this); for (let j = 0; j < xs.length; j++) add(xs[j]); r.length = m; return r; }`,
	join: `function (sep) { const n = this.length; const s = sep === undefined ? ',' : \`\${sep}\`; let r = ''; for (let k = 0; k < n; k++) { if (k > 0) r = r + s; const v = this[k]; r = r + ((v ?? null) === null ? '' : \`\${v}\`); } return r; }`,
	includes: `function (x) { const n = this.length; for (let k = 0; k < n; k++) { const v = this[k]; if (v === x || (v !== v && x !== x)) return true; } return false; }`,
	entries: `function () { const xs = []; for (let k = 0; k < this.length; k++) xs[k] = [k, this[k]]; return xs; }`,
	'@@iterator': `function () { const a = this; let i = 0, end = false; return { next: () => { if (end || i >= a.length) { end = true; return { value: undefined, done: true }; } i++; return { value: a[i - 1], done: false }; } }; }`,
	indexOf: `function (x) { const n = this.length; for (let k = 0; k < n; k++) { if (k in this) { if (this[k] === x) return k; } } return -1; }`
};

/** `Map` and `Set` (ECMA-262 24.1, 24.2), without the order of a deletion during an iteration. */
const COLLECTIONS = `
class Map {
	#ks = []; #vs = [];
	constructor(xs) { if (xs !== undefined && xs !== null) for (const [k, v] of xs) this.set(k, v); }
	#at(k) { for (let i = 0; i < this.#ks.length; i++) { const x = this.#ks[i]; if (x === k || (x !== x && k !== k)) return i; } return -1; }
	get size() { return this.#ks.length; }
	get(k) { const i = this.#at(k); return i < 0 ? undefined : this.#vs[i]; }
	has(k) { return this.#at(k) >= 0; }
	set(k, v) { const i = this.#at(k); if (i < 0) { this.#ks.push(k === 0 ? 0 : k); this.#vs.push(v); } else this.#vs[i] = v; return this; }
	delete(k) { const i = this.#at(k); if (i < 0) return false; this.#ks = this.#ks.filter((x, j) => j !== i); this.#vs = this.#vs.filter((x, j) => j !== i); return true; }
	clear() { this.#ks = []; this.#vs = []; }
	forEach(f) { for (let i = 0; i < this.#ks.length; i++) f(this.#vs[i], this.#ks[i], this); }
	keys() { return this.#ks.slice(); }
	values() { return this.#vs.slice(); }
	[Symbol.iterator]() { return this.#ks.map((k, i) => [k, this.#vs[i]])[Symbol.iterator](); }
}
class Set {
	#m = new Map();
	constructor(xs) { if (xs !== undefined && xs !== null) for (const x of xs) this.add(x); }
	get size() { return this.#m.size; }
	add(x) { this.#m.set(x, x); return this; }
	has(x) { return this.#m.has(x); }
	delete(x) { return this.#m.delete(x); }
	clear() { this.#m.clear(); }
	forEach(f) { this.#m.forEach((v, x) => f(x, x, this)); }
	[Symbol.iterator]() { return this.#m.keys()[Symbol.iterator](); }
}`;

/** Symbols and functions of the host (p.js): `s1`, `s2`, `count(...)` and `tick()`. */
const SYMBOLS = { s1: 51, s2: 52 };
/** The well-known Symbols of the model. */
const KNOWN = { toPrimitive: 0, iterator: 1 };
const HOST = { count: 0, tick: 1 };

const undef = ['undef'];
/** @param {number} n */
const num = (n) => ['lit', { bits: String(new BigUint64Array(new Float64Array([n]).buffer)[0]) }];
const str = (/** @type {string} */ s) => ['lit', s];

/**
 * `late` is a state variable or a derived that is used before its declaration: a variable with its getter and its setter.
 * @typedef {{ k: 'var' | 'cell' | 'sig' | 'der' | 'late' | 'sym', id: number, raw?: boolean }} Bind
 * @typedef {Map<string, Bind>} Scope
 */
class Translator {
	fns = /** @type {any[]} */ ([]);
	cls = /** @type {any[]} */ ([]);
	n = 0;
	slot = 1000;
	/** the names that are assigned somewhere */
	assigned = new Set();
	sym = 1000;
	/** a component in legacy mode: a change of an object of a variable is a write of the variable */
	legacy = false;
	/** the labels that `break` and `continue` without a label leave */
	exits = /** @type {[number, number][]} */ ([]);
	labels = /** @type {Map<string, [number, number]>} */ (new Map());

	/** @param {any} node */
	collect(node) {
		if (Array.isArray(node)) return node.forEach((x) => this.collect(x));
		if (!node || typeof node !== 'object') return;
		if (node.type === 'AssignmentExpression' && node.left.type === 'Identifier') this.assigned.add(node.left.name);
		if (node.type === 'UpdateExpression' && node.argument.type === 'Identifier') this.assigned.add(node.argument.name);
		if (node.type === 'AssignmentExpression' && node.left.type.endsWith('Pattern')) for (const x of names(node.left)) this.assigned.add(x);
		for (const [k, v] of Object.entries(node)) if (k !== 'type' && typeof v === 'object') this.collect(v);
	}

	id() { return this.n++; }

	/** @param {Scope} sc @param {string} name @param {Bind['k']} k @param {boolean} [raw] @returns {[Scope, number]} */
	bind(sc, name, k, raw) {
		const id = this.id();
		return [new Map(sc).set(name, { k, id, raw }), id];
	}

	/** @param {any} f @param {Scope} sc @returns {number} the code of a function */
	fn(f, sc) {
		const ps = [];
		let rest = null;
		for (const p of f.params) {
			if (p.type === 'RestElement') { const [s, id] = this.bind(sc, p.argument.name, 'var'); sc = s; rest = id; continue; }
			const [q, d] = p.type === 'AssignmentPattern' ? [p.left, this.e(p.right, sc)] : [p, null];
			const [m, s] = this.pat(q, sc, null);
			sc = s;
			ps.push([m, d]);
		}
		const i = this.fns.length;
		this.fns.push(null);
		const out = [this.exits, this.labels];
		[this.exits, this.labels] = [[], new Map()];
		const body = f.body.type === 'BlockStatement' ? this.block(f.body.body, sc, () => undef) : ['ret', this.e(f.body, sc)];
		[this.exits, this.labels] = /** @type {any} */ (out);
		this.fns[i] = { ps, rest, body, arrow: f.type === 'ArrowFunctionExpression' };
		return i;
	}

	/**
	 * A pattern; `state` is null, or tells for `$state` patterns whether they are raw.
	 * @param {any} p @param {Scope} sc @param {boolean | null} state @returns {[any, Scope]}
	 */
	pat(p, sc, state) {
		if (p.type === 'Identifier') {
			if (state === null && this.early.has(p.name) && sc.get(p.name)?.id === this.late(p.name)) throw new Error(`not covered: ${p.name} is used before its declaration`);
			if (state !== null) { const [s, id] = this.bind(sc, p.name, 'sig', state); return [['sig', state, id], s]; }
			const k = this.assigned.has(p.name) ? 'cell' : 'var';
			const [s, id] = this.bind(sc, p.name, k);
			return [[k, id], s];
		}
		/** @type {((q: any) => any)[]} */
		const parts = [];
		const def = (/** @type {any} */ v) => (v.type === 'AssignmentPattern' ? [v.left, this.e(v.right, sc)] : [v, null]);
		if (p.type === 'ObjectPattern') {
			const used = [];
			for (const q of p.properties) {
				if (q.type === 'RestElement') {
					const [m, s] = this.pat(q.argument, sc, state);
					const ks = [...used];
					sc = s;
					parts.push(() => ['restO', ks, m]);
					continue;
				}
				const k = q.key.type === 'Identifier' ? q.key.name : q.key.value;
				used.push(k);
				const [t, d] = def(q.value);
				const [m, s] = this.pat(t, sc, state);
				sc = s;
				parts.push((r) => ['prop', k, d, m, r]);
			}
		} else {
			parts.push((r) => ['iter', p.elements.at(-1)?.type === 'RestElement' ? null : p.elements.length, r]);
			p.elements.forEach((/** @type {any} */ q, /** @type {number} */ i) => {
				if (!q) return;
				if (q.type === 'RestElement') {
					const [m, s] = this.pat(q.argument, sc, state);
					sc = s;
					parts.push(() => ['restA', i, m]);
					return;
				}
				const [t, d] = def(q);
				const [m, s] = this.pat(t, sc, state);
				sc = s;
				parts.push((r) => ['elem', i, d, m, r]);
			});
		}
		return [parts.reduceRight((r, f) => f(r), ['done']), sc];
	}

	/** @param {any} c a call @returns {string | null} the rune */
	rune(c) {
		if (c?.type !== 'CallExpression') return null;
		const f = c.callee;
		const name = f.type === 'Identifier' ? f.name : f.type === 'MemberExpression' && f.object.type === 'Identifier' ? `${f.object.name}.${f.property.name}` : '';
		return name.startsWith('$') ? name : null;
	}

	/** The function of `$derived(e)` or `$derived.by(f)`. @param {any} init @param {Scope} sc */
	derived(init, sc) {
		const a = init.arguments[0];
		return this.fn({ type: 'ArrowFunctionExpression', params: [], body: this.rune(init) === '$derived.by' ? { type: 'CallExpression', callee: a, arguments: [] } : a }, sc);
	}

	/** @param {any} d a declarator @param {Scope} sc @param {(sc: Scope) => any} next */
	declare(d, sc, next) {
		if (d.id.type === 'Identifier' && this.early.has(d.id.name)) {
			// the variable exists already: it is initialized now
			const b = /** @type {Bind} */ (sc.get(d.id.name));
			if (b.k === 'cell') return ['seq', ['iniC', b.id, d.init ? this.e(d.init, sc) : undef], next(sc)];
			this.early.delete(d.id.name);
			const e = (/** @type {string} */ code) => this.e(program(`(${code});`)[0].expression, sc2);
			let sc2 = sc;
			const r = this.declare(d, sc, (s) => {
				sc2 = s;
				const x = d.id.name;
				const w = b.raw === undefined ? 'undefined' : `(v) => ${x} = v`;
				return ['seq', ['iniC', b.id, e(`{ g: () => ${x}, s: ${w} }`)], next(s)];
			});
			return r;
		}
		const rune = this.rune(d.init);
		if (rune === '$state' || rune === '$state.raw') {
			const raw = rune === '$state.raw';
			const v = d.init.arguments.length ? this.e(d.init.arguments[0], sc) : undef;
			if (d.id.type !== 'Identifier') { const [m, s] = this.pat(d.id, sc, raw); return ['letP', m, v, next(s)]; }
			const [s, id] = this.bind(sc, d.id.name, 'sig', raw);
			return ['letS', raw, id, v, next(s)];
		}
		if (rune === '$derived' || rune === '$derived.by') {
			const f = this.derived(d.init, sc);
			const [s, id] = this.bind(sc, d.id.name, 'der');
			return ['letD', id, f, next(s)];
		}
		const v = d.init ? this.e(d.init, sc) : undef;
		const [m, s] = this.pat(d.id, sc, null);
		return m[0] === 'var' ? ['letv', m[1], v, next(s)] : m[0] === 'cell' ? ['letC', m[1], v, next(s)] : ['letP', m, v, next(s)];
	}

	/** the variables of the open blocks that are used before their declaration */
	early = /** @type {Map<string, number>} */ (new Map());
	/** @param {string} x */
	late(x) { return this.early.get(x) ?? -1; }

	/** Statements, and what follows them in their scope. @param {any[]} ss @param {Scope} sc @param {(sc: Scope) => any} end @returns {any} */
	block(ss, sc, end) {
		/** @type {[string, number][]} */
		const ids = [];
		const out = this.early;
		this.early = new Map(out);
		const seen = new Set();
		for (const s of ss) {
			const own = s.type === 'VariableDeclaration' ? s.declarations.flatMap((/** @type {any} */ d) => names(d.id)) : s.type === 'ClassDeclaration' ? [s.id.name] : [];
			// a function can be called before a declaration that follows it
			const used = mentioned([s]);
			if (s.type === 'VariableDeclaration') mentioned(s.declarations.map((/** @type {any} */ d) => d.init), seen);
			for (const x of own) { this.early.delete(x); if (!seen.has(x)) continue;
				const d = s.type === 'VariableDeclaration' && s.declarations.find((/** @type {any} */ d) => d.id.name === x);
				const rune = d && this.rune(d.init);
				const [t, id] = this.bind(sc, x, rune ? 'late' : 'cell', rune && (rune.startsWith('$state') || s.kind === 'let') ? false : undefined);
				sc = t; ids.push(['letU', id]); this.early.set(x, id);
			}
			for (const x of used) seen.add(x);
			if (s.type === 'FunctionDeclaration') { this.early.delete(s.id.name); const [t, id] = this.bind(sc, s.id.name, 'cell'); sc = t; ids.push(['letC', id]); }
		}
		const first = ss.filter((s) => s.type === 'FunctionDeclaration').map((s) => ['asgC', /** @type {Bind} */ (sc.get(s.id.name)).id, ['fn', this.fn(s, sc)]]);
		const body = first.reduceRight((b, f) => ['seq', f, b], this.stmts(ss.filter((s) => s.type !== 'FunctionDeclaration'), sc, end));
		this.early = out;
		return ids.reduceRight((b, [k, id]) => (k === 'letU' ? ['letU', id, b] : ['letC', id, undef, b]), body);
	}

	/** @param {any[]} ss @param {Scope} sc @param {(sc: Scope) => any} end @returns {any} */
	stmts([s, ...ss], sc, end) {
		if (!s) return end(sc);
		const next = (/** @type {Scope} */ sc) => this.stmts(ss, sc, end);
		if (s.type === 'VariableDeclaration') {
			const go = (/** @type {number} */ i) => (/** @type {Scope} */ sc) => (i === s.declarations.length ? next(sc) : this.declare(s.declarations[i], sc, go(i + 1)));
			return go(0)(sc);
		}
		if (s.type === 'ClassDeclaration') { const c = this.class(s, sc);
			if (this.early.has(s.id.name)) return ['seq', ['iniC', this.late(s.id.name), c], next(sc)];
			const [t, id] = this.bind(sc, s.id.name, 'var'); return ['letv', id, c, next(t)]; }
		const first = this.s(s, sc);
		return ss.length || end !== done ? ['seq', first, next(sc)] : first;
	}

	/** One statement. @param {any} s @param {Scope} sc @returns {any} */
	s(s, sc) {
		switch (s.type) {
			case 'ExpressionStatement': return this.e(s.expression, sc);
			case 'BlockStatement': return this.block(s.body, sc, () => undef);
			case 'EmptyStatement': return undef;
			case 'ReturnStatement': return ['ret', s.argument ? this.e(s.argument, sc) : undef];
			case 'ThrowStatement': return ['thr', this.e(s.argument, sc)];
			case 'IfStatement': return ['cond', this.e(s.test, sc), this.s(s.consequent, sc), s.alternate ? this.s(s.alternate, sc) : undef];
			case 'WhileStatement': return this.loop(null, (next) => ['whl', this.e(s.test, sc), next(() => this.s(s.body, sc))]);
			case 'DoWhileStatement': {
				const id = this.id();
				return ['letC', id, ['lit', true], this.loop(null, (next) => ['whl', ['or', ['cell', id], this.e(s.test, sc)], ['seq', ['asgC', id, ['lit', false]], next(() => this.s(s.body, sc))]])];
			}
			case 'ForStatement': {
				const loop = (/** @type {Scope} */ sc) => this.loop(null, (next) => ['whl', s.test ? this.e(s.test, sc) : ['lit', true], ['seq', next(() => this.s(s.body, sc)), s.update ? this.e(s.update, sc) : undef]]);
				return s.init === null ? loop(sc) : s.init.type === 'VariableDeclaration' ? this.decls(s.init.declarations, sc, loop) : ['seq', this.e(s.init, sc), loop(sc)];
			}
			case 'ForInStatement':
				return this.s({ ...s, type: 'ForOfStatement', right: { type: 'CallExpression', callee: { type: 'MemberExpression', object: { type: 'Identifier', name: 'Object' }, property: { type: 'Identifier', name: 'keys' } }, arguments: [s.right] } }, sc);
			case 'ForOfStatement': {
				// ForIn/OfBodyEvaluation (ECMA-262 14.7.5.7): an iterator that is not at its end is closed
				const [it, nx, r, open] = [this.id(), this.id(), this.id(), this.id()];
				const [m, t] = this.pat(s.left.declarations[0].id, sc, null);
				const f = this.id();
				const step = ['letv', r, ['callT', ['var', nx], ['var', it], []], ['cond', ['get', ['var', r], str('done')], ['lit', false], ['seq', ['asgC', open, ['obj', [[str('v'), ['get', ['var', r], str('value')]]]]], ['lit', true]]]];
				// the variables of the loop exist without a value while the iterable is evaluated (14.7.5.6)
				const used = mentioned([s.right]);
				let rs = sc;
				/** @type {number[]} */
				const us = [];
				for (const x of names(s.left.declarations[0].id)) if (used.has(x)) { const [t, id] = this.bind(rs, x, 'cell'); rs = t; us.push(id); }
				const right = us.reduceRight((b, id) => ['letU', id, b], this.e(s.right, rs));
				return ['letv', it, ['callM', right, ['lit', { sym: KNOWN.iterator }], []], ['letv', nx, ['get', ['var', it], str('next')], ['letC', open, undef,
					['fin', this.loop(null, (next) => ['whl', step, ['seq', next(() => ['letP', m, ['get', ['cell', open], str('v')], this.s(s.body, t)]), ['asgC', open, undef]]]),
						['cond', ['cell', open], ['letv', f, ['get', ['var', it], str('return')], ['cond', ['bin', '===', ['var', f], undef], undef, ['callT', ['var', f], ['var', it], []]]], undef]]]]];
			}
			case 'LabeledStatement': {
				const l = this.id();
				const at = /** @type {[number, number]} */ ([l, -1]);
				this.labels.set(s.label.name, at);
				this.label = at;
				const b = this.s(s.body, sc);
				this.labels.delete(s.label.name);
				return ['lab', l, b];
			}
			case 'BreakStatement': return ['brk', (s.label ? this.labels.get(s.label.name) : this.exits.at(-1))?.[0]];
			case 'ContinueStatement': return ['brk', (s.label ? this.labels.get(s.label.name) : this.exits.at(-1))?.[1]];
			case 'TryStatement': {
				let r = this.s(s.block, sc);
				if (s.handler) {
					const e = this.id();
					const [m, t] = s.handler.param ? this.pat(s.handler.param, sc, null) : [['done'], sc];
					r = ['try', r, e, ['letP', m, ['var', e], this.s(s.handler.body, t)]];
				}
				return s.finalizer ? ['fin', r, this.s(s.finalizer, sc)] : r;
			}
			default: throw new Error(`not covered: ${s.type}`);
		}
	}

	/** the label of the loop that follows */
	label = /** @type {[number, number] | null} */ (null);

	/** A loop, which `break` leaves; `next` makes a body that `continue` leaves. @param {null} _ @param {(next: (b: () => any) => any) => any} f */
	loop(_, f) {
		const [out, end] = [this.id(), this.id()];
		if (this.label) this.label[1] = end;
		this.label = null;
		return ['lab', out, f((b) => { this.exits.push([out, end]); const r = ['lab', end, b()]; this.exits.pop(); return r; })];
	}

	/** @param {any[]} ds @param {Scope} sc @param {(sc: Scope) => any} next @returns {any} */
	decls([d, ...ds], sc, next) { return this.declare(d, sc, (s) => (ds.length ? this.decls(ds, s, next) : next(s))); }

	/** The accessors of one key are one property. @param {any[][]} out @param {any} k @param {'get' | 'set'} kind @param {number} f */
	half(out, k, kind, f) {
		const old = out.find((x) => x.length === 3 && JSON.stringify(x[0]) === JSON.stringify(k));
		const row = old ?? [k, null, null];
		if (!old) out.push(row);
		row[kind === 'get' ? 1 : 2] = f;
	}

	/** @param {any} c @param {Scope} sc */
	class(c, sc) {
		const parent = c.superClass ? this.e(c.superClass, sc) : null;
		let name = null;
		if (c.id) { const [t, id] = this.bind(sc, c.id.name, 'var'); sc = t; name = id; }
		// a private name is a Symbol of its own
		for (const m of c.body.body) if (m.key?.type === 'PrivateIdentifier' && !sc.has(`#${m.key.name}`)) sc = new Map(sc).set(`#${m.key.name}`, { k: 'sym', id: this.sym++ });
		for (const m of c.body.body) if (m.key?.type === 'PrivateIdentifier' && c.superClass) sc = new Map(sc).set(`#${m.key.name}`, { k: 'sym', id: this.sym++ });
		const fields = [], meths = [], sfields = [], statics = [];
		let ctor = null;
		for (const m of c.body.body) {
			const k = m.key.type === 'PrivateIdentifier' ? { sym: /** @type {Bind} */ (sc.get(`#${m.key.name}`)).id } : m.computed ? { sym: KNOWN[/** @type {'iterator'} */ (m.key.property.name)] } : m.key.name ?? String(m.key.value);
			const [fs, ms] = m.static ? [sfields, statics] : [fields, meths];
			if (m.type === 'MethodDefinition') {
				const f = this.fn(m.value, sc);
				if (m.kind === 'constructor') ctor = f;
				else if (m.kind === 'method') ms.push([k, f]);
				else this.half(ms, k, m.kind, f);
				continue;
			}
			const rune = this.rune(m.value);
			if (rune === '$derived' || rune === '$derived.by') fs.push([k, 'der', this.slot++, this.derived(m.value, sc), undef]);
			else if (rune) fs.push([k, rune === '$state.raw' ? 'raw' : 'state', this.slot++, 0, m.value.arguments.length ? this.e(m.value.arguments[0], sc) : undef]);
			else fs.push([k, 'plain', 0, 0, m.value ? this.e(m.value, sc) : undef]);
		}
		this.cls.push({ fields, meths, ctor, parent, statics, sfields, name });
		return ['cls', this.cls.length - 1];
	}

	/** @param {any[]} as @param {Scope} sc */
	args(as, sc) { return as.map((a) => (a.type === 'SpreadElement' ? [true, this.e(a.argument, sc)] : [false, this.e(a, sc)])); }

	/** @param {any} m a member expression @param {Scope} sc */
	key(m, sc) { return m.computed ? this.e(m.property, sc) : m.property.type === 'PrivateIdentifier' ? ['lit', { sym: /** @type {Bind} */ (sc.get(`#${m.property.name}`)).id }] : str(m.property.name); }

	/** Assigns to a name or a property what `f` makes of the old value (`null`: it is not read). @param {any} t @param {Scope} sc @param {(old: any) => any} f @param {boolean} read */
	assign(t, sc, f, read) {
		if (t.type === 'Identifier') {
			const b = /** @type {Bind} */ (sc.get(t.name));
			if (b.k === 'late') return ['callM', ['cell', b.id], str('s'), [[false, f(this.e(t, sc))]]];
			const v = f([b.k, b.id]);
			return b.k === 'sig' ? ['asgS', b.raw, b.id, v] : b.k === 'der' ? ['asgD', b.id, v] : ['asgC', b.id, v];
		}
		if (this.legacy) {
			let r = t;
			while (r.type === 'MemberExpression') r = r.object;
			const b = r.type === 'Identifier' && sc.get(r.name);
			// $.mutate: the variable is written with the value that it has
			if (b && b.k === 'sig') { const v = this.id(); this.legacy = false; const e = this.assign(t, sc, f, read); this.legacy = true; return ['letv', v, e, ['seq', ['asgS', true, b.id, ['untrack', ['sig', b.id]]], ['var', v]]]; }
		}
		const o0 = t.object.type === 'Super' ? ['this'] : this.e(t.object, sc);
		if (!read) return ['set', o0, this.key(t, sc), f(null)];
		const [o, k] = [this.id(), this.id()];
		return ['letv', o, o0, ['letv', k, this.key(t, sc), ['set', ['var', o], ['var', k], f(['get', ['var', o], ['var', k]])]]];
	}

	/** An assignment with a pattern: the parts are variables first. @param {any} e @param {Scope} sc */
	spread(e, sc) {
		const v = this.id();
		/** @type {any} */
		const members = {};
		const plain = (/** @type {any} */ p) => {
			if (Array.isArray(p)) return p.map(plain);
			if (!p || typeof p !== 'object') return p;
			if (p.type === 'MemberExpression') { const name = `$m${this.id()}`; members[name] = p; return { type: 'Identifier', name }; }
			if (p.type === 'AssignmentPattern') return { ...p, left: plain(p.left) };
			return Object.fromEntries(Object.entries(p).map(([k, x]) => [k, k === 'key' ? x : plain(x)]));
		};
		const left = plain(e.left);
		const [m, t] = this.pat(left, sc, null);
		const back = names(left).map((x) => this.assign(members[x] ?? { type: 'Identifier', name: x }, sc, () => { const b = /** @type {Bind} */ (t.get(x)); return [b.k, b.id]; }, false));
		return ['letv', v, this.e(e.right, sc), ['letP', m, ['var', v], back.reduceRight((b, a) => ['seq', a, b], ['var', v])]];
	}

	/** An expression. @param {any} e @param {Scope} sc @returns {any} */
	e(e, sc) {
		const go = (/** @type {any} */ x) => this.e(x, sc);
		switch (e.type) {
			case 'Literal': return e.bigint ? ['lit', { big: e.bigint }] : typeof e.value === 'number' ? num(e.value) : ['lit', e.value];
			case 'TemplateLiteral':
				return e.expressions.reduce((/** @type {any} */ a, /** @type {any} */ x, /** @type {number} */ i) => ['bin', '+', ['bin', '+', a, ['str', go(x)]], str(e.quasis[i + 1].value.cooked)], str(e.quasis[0].value.cooked));
			case 'Identifier': {
				const b = sc.get(e.name);
				if (b) return b.k === 'late' ? ['callM', ['cell', b.id], str('g'), []] : [b.k, b.id];
				if (e.name === 'undefined') return undef;
				if (e.name === 'NaN' || e.name === 'Infinity') return num(Number(e.name));
				if (e.name in SYMBOLS) return ['lit', { sym: SYMBOLS[/** @type {'s1'} */ (e.name)] }];
				throw new Error(`no variable ${e.name}`);
			}
			case 'ThisExpression': return ['this'];
			case 'ArrayExpression': return ['arr', this.args(e.elements, sc)];
			case 'ObjectExpression':
			{
				/** @type {any[][]} */
				const ps = [];
				for (const p of e.properties) {
					const k = p.type === 'SpreadElement' ? null : p.computed ? go(p.key) : str(p.key.type === 'Identifier' ? p.key.name : String(p.key.value));
					if (p.kind === 'get' || p.kind === 'set') this.half(ps, k, p.kind, this.fn(p.value, sc));
					else ps.push([k, go(p.argument ?? p.value)]);
				}
				return ['obj', ps.map((p) => (p.length === 3 ? [p[0], ['acc', p[1], p[2]]] : p))];
			}
			case 'ArrowFunctionExpression':
			case 'FunctionExpression': return ['fn', this.fn(e, sc)];
			case 'ClassExpression': return this.class(e, sc);
			case 'UnaryExpression':
				if (e.operator === 'delete') return ['del', go(e.argument.object), this.key(e.argument, sc)];
				if (e.operator === '-' && e.argument.type === 'Literal' && typeof e.argument.value === 'number') return num(-e.argument.value);
				return ['un', e.operator, go(e.argument)];
			case 'BinaryExpression': return e.operator === 'in' ? ['has', go(e.left), go(e.right)] : ['bin', e.operator, go(e.left), go(e.right)];
			case 'LogicalExpression': return [{ '&&': 'and', '||': 'or', '??': 'coal' }[/** @type {'&&'} */ (e.operator)], go(e.left), go(e.right)];
			case 'ConditionalExpression': return ['cond', go(e.test), go(e.consequent), go(e.alternate)];
			case 'SequenceExpression': return e.expressions.map(go).reduceRight((/** @type {any} */ b, /** @type {any} */ a) => ['seq', a, b]);
			case 'AssignmentExpression':
				if (e.left.type.endsWith('Pattern')) return this.spread(e, sc);
				if (['||=', '&&=', '??='].includes(e.operator)) {
					const op = { '&&': 'and', '||': 'or', '??': 'coal' }[/** @type {'&&'} */ (e.operator.slice(0, -1))];
					const [o, k] = [this.id(), this.id()];
					// a state variable is always written, also when the operator short-circuits (state.decl.logical-assignment)
					if (e.left.type === 'Identifier' && ['sig', 'der'].includes(/** @type {Bind} */ (sc.get(e.left.name)).k)) return this.assign(e.left, sc, () => [op, go(e.left), go(e.right)], false);
					if (e.left.type === 'Identifier') return [op, go(e.left), this.assign(e.left, sc, () => go(e.right), false)];
					return ['letv', o, go(e.left.object), ['letv', k, this.key(e.left, sc), [op, ['get', ['var', o], ['var', k]], ['set', ['var', o], ['var', k], go(e.right)]]]];
				}
				return this.assign(e.left, sc, (old) => (e.operator === '=' ? go(e.right) : ['bin', e.operator.slice(0, -1), old, go(e.right)]), e.operator !== '=');
			case 'UpdateExpression': {
				// ToNumeric (ECMA-262 7.1.3) of the old value, which the postfix form has as its value
				const [old, v] = [this.id(), this.id()];
				const big = (/** @type {any} */ x, /** @type {any} */ a, /** @type {any} */ b) => ['cond', ['bin', '===', ['un', 'typeof', x], str('bigint')], a, b];
				const step = (/** @type {any} */ x) => ['seq', ['iniC', old, ['letv', v, x, big(['var', v], ['var', v], ['un', '+', ['var', v]])]],
					['bin', e.operator[0], ['cell', old], big(['cell', old], ['lit', { big: '1' }], num(1))]];
				if (e.argument.type === 'Identifier') {
					const n = ['var', old];
					const sum = ['bin', e.operator[0], n, big(n, ['lit', { big: '1' }], num(1))];
					const set = this.assign(e.argument, sc, () => sum, false);
					return ['letv', v, go(e.argument), ['letv', old, big(['var', v], ['var', v], ['un', '+', ['var', v]]), e.prefix ? set : ['seq', set, n]]];
				}
				const set = this.assign(e.argument, sc, step, true);
				return ['letU', old, e.prefix ? set : ['seq', set, ['cell', old]]];
			}
			case 'MemberExpression': return this.chain(e, sc, (x) => x);
			case 'ChainExpression': return this.chain(e.expression, sc, (x) => x);
			case 'NewExpression': return ['new', go(e.callee), this.args(e.arguments, sc)];
			case 'CallExpression': return this.chain(e, sc, (x) => x);
			default: throw new Error(`not covered: ${e.type}`);
		}
	}

	/** A rune, or a function that is an expression of its own; null for another call. @param {any} e a call @param {Scope} sc @returns {any} */
	special(e, sc) {
		const [a, b] = e.arguments;
		const f = e.callee;
		if (f.type === 'Identifier' && !sc.has(f.name)) {
			if (f.name === 'print') return ['print', String(a.value), this.e(b, sc)];
			if (f.name === 'untrack') return ['untrack', ['call', this.e(a, sc), []]];
			if (f.name === 'String') return ['str', this.e(a, sc)];
			if (f.name in HOST) return ['host', HOST[/** @type {'count'} */ (f.name)], this.args(e.arguments, sc)];
		}
		if (f.type === 'Super') return ['supC', this.args(e.arguments, sc)];
		if (f.type === 'MemberExpression' && f.object.type === 'Super') return ['callT', ['sup', this.key(f, sc)], ['this'], this.args(e.arguments, sc)];
		if (f.type === 'MemberExpression' && f.property.name === 'call' && !f.computed) return ['callT', this.e(f.object, sc), this.e(a, sc), this.args(e.arguments.slice(1), sc)];
		if (f.type === 'Identifier' && f.name === 'Number' && !sc.has('Number')) return ['un', '+', this.e(a, sc)];
		const rune = this.rune(e);
		if (rune === '$state.snapshot') return ['snap', this.e(a, sc)];
		if (rune === '$state.eager') return ['eager', this.e(a, sc)];
		if (f.type === 'MemberExpression' && f.object.name === 'Object' && f.property.name === 'keys') return ['keys', this.e(a, sc)];
		return null;
	}

	/** A member expression or a call, whose object can be optional: `f` is what the rest of the chain does. @param {any} e @param {Scope} sc @param {(x: any) => any} f @returns {any} */
	chain(e, sc, f) {
		const opt = (/** @type {any} */ x, /** @type {(x: any) => any} */ g) => { const id = this.id(); return ['opt', x, id, g(['var', id])]; };
		if (e.type === 'MemberExpression' && e.object.type === 'Super') return f(['sup', this.key(e, sc)]);
		if (e.type === 'MemberExpression' && e.object.name === 'Symbol' && e.property.name in KNOWN) return f(['lit', { sym: KNOWN[/** @type {'iterator'} */ (e.property.name)] }]);
		if (e.type === 'MemberExpression') {
			const g = (/** @type {any} */ o) => f(['get', o, this.key(e, sc)]);
			return this.chain(e.object, sc, (o) => (e.optional ? opt(o, g) : g(o)));
		}
		const own = e.type === 'CallExpression' && this.special(e, sc);
		if (own) return f(own);
		if (e.type === 'CallExpression' && e.callee.type === 'MemberExpression') {
			const m = e.callee;
			const g = (/** @type {any} */ o) => f(['callM', o, this.key(m, sc), this.args(e.arguments, sc)]);
			return this.chain(m.object, sc, (o) => (m.optional ? opt(o, g) : g(o)));
		}
		if (e.type === 'CallExpression') {
			const g = (/** @type {any} */ o) => f(['call', o, this.args(e.arguments, sc)]);
			return this.chain(e.callee, sc, (o) => (e.optional ? opt(o, g) : g(o)));
		}
		return f(this.e(e, sc));
	}
}
const done = () => undef;


/** The names of a pattern. @param {any} p @returns {string[]} */
const names = (p) => (!p ? [] : p.type === 'Identifier' ? [p.name] : p.type === 'ObjectPattern' ? p.properties.flatMap((/** @type {any} */ q) => names(q.type === 'RestElement' ? q.argument : q.value))
	: p.type === 'ArrayPattern' ? p.elements.flatMap(names) : names(p.type === 'RestElement' ? p.argument : p.left));

/** The names that a program mentions. @param {any} node @param {Set<string>} [out] */
const mentioned = (node, out = new Set()) => {
	if (Array.isArray(node)) node.forEach((x) => mentioned(x, out));
	else if (node && typeof node === 'object') {
		if (node.type === 'Identifier') out.add(node.name);
		for (const [k, v] of Object.entries(node)) if (typeof v === 'object' && !(k === 'property' && !node.computed) && !(k === 'key' && !node.computed)) mentioned(v, out);
	}
	return out;
};

/** @param {string} code */
const program = (code) => /** @type {any[]} */ (/** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module', allowReturnOutsideFunction: true })).body);

/**
 * The input of the model.
 * @param {{ script: string, view: [string, string][], acts: string[], legacy?: boolean }} t
 * @param {(number | 'unmount')[]} steps
 */
export function toModel(t, steps) {
	const tr = new Translator();
	const all = [t.script, ...t.view.map(([, e]) => e), ...t.acts].join(' ');
	const body = program(`${/\b(Map|Set)\b/.test(all) ? COLLECTIONS : ''}${t.script}`);
	tr.legacy = !!t.legacy;
	if (t.legacy) for (const s of body) if (s.type === 'VariableDeclaration' && s.kind === 'let') for (const d of s.declarations)
		d.init = { type: 'CallExpression', callee: { type: 'MemberExpression', object: { type: 'Identifier', name: '$state' }, property: { type: 'Identifier', name: 'raw' } }, arguments: d.init ? [d.init] : [] };
	const effects = body.filter((s) => s.type === 'ExpressionStatement' && tr.rune(s.expression) === '$effect');
	const view = t.view.map(([, e]) => program(`(${e});`)[0].expression);
	const acts = t.acts.map((a) => program(`() => { ${a} };`)[0].expression);
	const lib = Object.entries(LIB).map(([k, f]) => [k, program(`(${f});`)[0].expression]);
	tr.collect([body, view, acts, lib]);
	/** @type {any} */
	const codes = {};
	for (const [k, f] of lib) codes[/** @type {string} */ (k)] = tr.fn(f, new Map());
	const script = tr.block(body.filter((s) => !effects.includes(s)), new Map(), (sc) => ['arr', [
		...view.map((e) => [false, ['fn', tr.fn({ type: 'ArrowFunctionExpression', params: [], body: e }, sc)]]),
		...effects.map((s) => [false, tr.e(s.expression.arguments[0], sc)]),
		...acts.map((f) => [false, tr.e(f, sc)])
	]]);
	return { fns: tr.fns, cls: tr.cls, lib: codes, script, watch: [...t.view.map(([k]) => k), ...effects.map(() => 'effect')], acts: steps, safe: !!t.legacy };
}
