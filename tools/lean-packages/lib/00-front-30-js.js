/**
 * JavaScript of the generated tests of tools/lean-packages/00-front-30.js, as input of `svelte-model js-values`: a script is parsed, its
 * names are resolved, and it becomes an expression of the Lean type `Ex` (formal/lean/SvelteReactivity/Pkg00Front30Js.lean).
 *
 * The part of the language that this translates is that of `Ex`. A program with something else throws an error here. A `for`-`of` loop
 * iterates over a copy, and a `let` of a `for` head is one variable for all iterations; no test can tell.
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
	slice: `function (s, e) { const n = this.length; const r = []; let m = 0; for (let k = s ?? 0; k < (e ?? n); k++) { if (k in this) r[m] = this[k]; m = m + 1; } r.length = m; return r; }`,
	concat: `function (...xs) { const r = []; let m = 0; const add = (o) => { const n = o.length; for (let k = 0; k < n; k++) { if (k in o) r[m] = o[k]; m = m + 1; } }; add(this); for (let j = 0; j < xs.length; j++) add(xs[j]); r.length = m; return r; }`,
	join: `function (sep) { const n = this.length; const s = sep === undefined ? ',' : \`\${sep}\`; let r = ''; for (let k = 0; k < n; k++) { if (k > 0) r = r + s; const v = this[k]; r = r + ((v ?? null) === null ? '' : \`\${v}\`); } return r; }`,
	includes: `function (x) { const n = this.length; for (let k = 0; k < n; k++) { const v = this[k]; if (v === x || (v !== v && x !== x)) return true; } return false; }`,
	indexOf: `function (x) { const n = this.length; for (let k = 0; k < n; k++) { if (k in this) { if (this[k] === x) return k; } } return -1; }`
};

/** Symbols and functions of the host (p.js): `s1`, `s2`, `count(...)` and `tick()`. */
const SYMBOLS = { s1: 51, s2: 52 };
const HOST = { count: 0, tick: 1 };

const undef = ['undef'];
/** @param {number} n */
const num = (n) => ['lit', { bits: String(new BigUint64Array(new Float64Array([n]).buffer)[0]) }];
const str = (/** @type {string} */ s) => ['lit', s];

/**
 * @typedef {{ k: 'var' | 'cell' | 'sig' | 'der', id: number, raw?: boolean }} Bind
 * @typedef {Map<string, Bind>} Scope
 */
class Translator {
	fns = /** @type {any[]} */ ([]);
	cls = /** @type {any[]} */ ([]);
	n = 0;
	slot = 1000;
	/** the names that are assigned somewhere */
	assigned = new Set();

	/** @param {any} node */
	collect(node) {
		if (Array.isArray(node)) return node.forEach((x) => this.collect(x));
		if (!node || typeof node !== 'object') return;
		if (node.type === 'AssignmentExpression' && node.left.type === 'Identifier') this.assigned.add(node.left.name);
		if (node.type === 'UpdateExpression' && node.argument.type === 'Identifier') this.assigned.add(node.argument.name);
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
		const body = f.body.type === 'BlockStatement' ? this.block(f.body.body, sc, () => undef) : ['ret', this.e(f.body, sc)];
		this.fns[i] = { ps, rest, body, arrow: f.type === 'ArrowFunctionExpression' };
		return i;
	}

	/**
	 * A pattern; `state` is null, or tells for `$state` patterns whether they are raw.
	 * @param {any} p @param {Scope} sc @param {boolean | null} state @returns {[any, Scope]}
	 */
	pat(p, sc, state) {
		if (p.type === 'Identifier') {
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

	/** Statements, and what follows them in their scope. @param {any[]} ss @param {Scope} sc @param {(sc: Scope) => any} end @returns {any} */
	block(ss, sc, end) {
		/** @type {number[]} */
		const ids = [];
		for (const s of ss) if (s.type === 'FunctionDeclaration') { const [t, id] = this.bind(sc, s.id.name, 'cell'); sc = t; ids.push(id); }
		return ids.reduceRight((b, id) => ['letC', id, undef, b], this.stmts(ss, sc, end));
	}

	/** @param {any[]} ss @param {Scope} sc @param {(sc: Scope) => any} end @returns {any} */
	stmts([s, ...ss], sc, end) {
		if (!s) return end(sc);
		const next = (/** @type {Scope} */ sc) => this.stmts(ss, sc, end);
		if (s.type === 'VariableDeclaration') {
			const go = (/** @type {number} */ i) => (/** @type {Scope} */ sc) => (i === s.declarations.length ? next(sc) : this.declare(s.declarations[i], sc, go(i + 1)));
			return go(0)(sc);
		}
		if (s.type === 'ClassDeclaration') { const c = this.class(s, sc); const [t, id] = this.bind(sc, s.id.name, 'var'); return ['letv', id, c, next(t)]; }
		if (s.type === 'FunctionDeclaration') return ['seq', ['asgC', /** @type {Bind} */ (sc.get(s.id.name)).id, ['fn', this.fn(s, sc)]], next(sc)];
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
			case 'WhileStatement': return ['whl', this.e(s.test, sc), this.s(s.body, sc)];
			case 'ForStatement': {
				const loop = (/** @type {Scope} */ sc) => ['whl', this.e(s.test, sc), ['seq', this.s(s.body, sc), this.e(s.update, sc)]];
				return this.declare(s.init.declarations[0], sc, loop);
			}
			case 'ForOfStatement': {
				const [list, i] = [this.id(), this.id()];
				const at = ['cell', i], len = ['get', ['var', list], str('length')];
				const [m, t] = this.pat(s.left.declarations[0].id, sc, null);
				return ['letv', list, ['arr', [[true, this.e(s.right, sc)]]], ['letC', i, num(0), ['whl', ['bin', '<', at, len],
					['seq', ['letP', m, ['get', ['var', list], at], this.s(s.body, t)], ['asgC', i, ['bin', '+', at, num(1)]]]]]];
			}
			case 'TryStatement': {
				const [t, id] = s.handler.param ? this.bind(sc, s.handler.param.name, 'var') : [sc, this.id()];
				return ['try', this.s(s.block, sc), id, this.s(s.handler.body, t)];
			}
			default: throw new Error(`not covered: ${s.type}`);
		}
	}

	/** @param {any} c @param {Scope} sc */
	class(c, sc) {
		const fields = [], meths = [];
		let ctor = null;
		for (const m of c.body.body) {
			const k = m.key.type === 'PrivateIdentifier' ? `#${m.key.name}` : m.key.name;
			if (m.type === 'MethodDefinition') {
				const f = this.fn(m.value, sc);
				if (m.kind === 'constructor') ctor = f;
				else meths.push([k, f]);
				continue;
			}
			const rune = this.rune(m.value);
			if (rune === '$derived' || rune === '$derived.by') fields.push([k, 'der', this.slot++, this.derived(m.value, sc), undef]);
			else if (rune) fields.push([k, rune === '$state.raw' ? 'raw' : 'state', this.slot++, 0, m.value.arguments.length ? this.e(m.value.arguments[0], sc) : undef]);
			else fields.push([k, 'plain', 0, 0, m.value ? this.e(m.value, sc) : undef]);
		}
		this.cls.push({ fields, meths, ctor });
		return ['cls', this.cls.length - 1];
	}

	/** @param {any[]} as @param {Scope} sc */
	args(as, sc) { return as.map((a) => (a.type === 'SpreadElement' ? [true, this.e(a.argument, sc)] : [false, this.e(a, sc)])); }

	/** @param {any} m a member expression @param {Scope} sc */
	key(m, sc) { return m.computed ? this.e(m.property, sc) : str(m.property.type === 'PrivateIdentifier' ? `#${m.property.name}` : m.property.name); }

	/** Assigns to a name or a property what `f` makes of the old value (`null`: it is not read). @param {any} t @param {Scope} sc @param {(old: any) => any} f @param {boolean} read */
	assign(t, sc, f, read) {
		if (t.type === 'Identifier') {
			const b = /** @type {Bind} */ (sc.get(t.name));
			const v = f([b.k, b.id]);
			return b.k === 'sig' ? ['asgS', b.raw, b.id, v] : ['asgC', b.id, v];
		}
		if (!read) return ['set', this.e(t.object, sc), this.key(t, sc), f(null)];
		const [o, k] = [this.id(), this.id()];
		return ['letv', o, this.e(t.object, sc), ['letv', k, this.key(t, sc), ['set', ['var', o], ['var', k], f(['get', ['var', o], ['var', k]])]]];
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
				if (b) return [b.k, b.id];
				if (e.name === 'undefined') return undef;
				if (e.name === 'NaN' || e.name === 'Infinity') return num(Number(e.name));
				if (e.name in SYMBOLS) return ['lit', { sym: SYMBOLS[/** @type {'s1'} */ (e.name)] }];
				throw new Error(`no variable ${e.name}`);
			}
			case 'ThisExpression': return ['this'];
			case 'ArrayExpression': return ['arr', this.args(e.elements, sc)];
			case 'ObjectExpression':
				return ['obj', e.properties.map((/** @type {any} */ p) => (p.type === 'SpreadElement' ? [null, go(p.argument)]
					: [p.computed ? go(p.key) : str(p.key.type === 'Identifier' ? p.key.name : String(p.key.value)), go(p.value)]))];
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
				return this.assign(e.left, sc, (old) => (e.operator === '=' ? go(e.right) : ['bin', e.operator.slice(0, -1), old, go(e.right)]), e.operator !== '=');
			case 'UpdateExpression': {
				const step = (/** @type {any} */ old) => ['bin', e.operator[0], old, num(1)];
				const set = this.assign(e.argument, sc, step, true);
				// the old value is the new one before the step
				return e.prefix ? set : ['bin', e.operator === '++' ? '-' : '+', set, num(1)];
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
		const rune = this.rune(e);
		if (rune === '$state.snapshot') return ['snap', this.e(a, sc)];
		if (rune === '$state.eager') return ['eager', this.e(a, sc)];
		if (f.type === 'MemberExpression' && f.object.name === 'Object' && f.property.name === 'keys') return ['keys', this.e(a, sc)];
		return null;
	}

	/** A member expression or a call, whose object can be optional: `f` is what the rest of the chain does. @param {any} e @param {Scope} sc @param {(x: any) => any} f @returns {any} */
	chain(e, sc, f) {
		const opt = (/** @type {any} */ x, /** @type {(x: any) => any} */ g) => { const id = this.id(); return ['opt', x, id, g(['var', id])]; };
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

/** @param {string} code */
const program = (code) => /** @type {any[]} */ (/** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module', allowReturnOutsideFunction: true })).body);

/**
 * The input of the model.
 * @param {{ script: string, view: [string, string][], acts: string[] }} t
 * @param {(number | 'unmount')[]} steps
 */
export function toModel(t, steps) {
	const tr = new Translator();
	const body = program(t.script);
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
	return { fns: tr.fns, cls: tr.cls, lib: codes, script, watch: [...t.view.map(([k]) => k), ...effects.map(() => 'effect')], acts: steps };
}
