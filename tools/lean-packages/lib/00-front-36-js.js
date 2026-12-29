/**
 * Parts of ECMAScript that package 00-front-36 adds to the programs of `svelte-model js-values`, as programs of the smaller language that
 * lib/00-front-33-js.js translates: `lower` gives the source of the same program without them. So the theorems about every expression of `Ex` hold for them.
 *
 *  * Generator functions (ECMA-262 27.5), in continuation-passing style: `yield` is a statement, the value of a declaration or of an assignment, or what
 *    `return` gives. A `yield` in another place or in a `try` is an error of this tool.
 *  * Constructors of a class with a parent (ECMA-262 10.2.2, 13.3.7): `this` before `super()` and a second `super()` are ReferenceErrors, `super()` in any
 *    place, and `return` with an object, with `undefined` (`this`) and with another value (a TypeError).
 *  * Private names of another object (ECMA-262 7.3.31 to 7.3.33): a TypeError if the object has not the name, and `#x in o`.
 *  * `Date` (ECMA-262 21.4) for a time value that the program gives, in UTC.
 */
import { parse } from 'acorn';

const DATE = `
class Date {
	#t;
	constructor(t) { this.#t = t instanceof Date ? t.getTime() : t; }
	getTime() { return this.#t; }
	setTime(t) { this.#t = t; return t; }
	valueOf() { return this.#t; }
	#civil() {
		const floor = (a, b) => (a - (((a % b) + b) % b)) / b;
		const z = floor(this.#t, 86400000) + 719468, era = floor(z, 146097), doe = z - era * 146097;
		const yoe = floor(doe - floor(doe, 1460) + floor(doe, 36524) - floor(doe, 146096), 365), doy = doe - (365 * yoe + floor(yoe, 4) - floor(yoe, 100)), mp = floor(5 * doy + 2, 153);
		const m = mp < 10 ? mp + 3 : mp - 9;
		return [yoe + era * 400 + (m <= 2 ? 1 : 0), m, doy - floor(153 * mp + 2, 5) + 1, ((this.#t % 86400000) + 86400000) % 86400000];
	}
	getUTCFullYear() { return this.#civil()[0]; }
	getUTCMonth() { return this.#civil()[1] - 1; }
	getUTCDate() { return this.#civil()[2]; }
	getUTCHours() { const s = this.#civil()[3]; return (s - s % 3600000) / 3600000; }
	toISOString() {
		const [y, m, d, s] = this.#civil();
		const pad = (n, k) => { let r = String(n); while (r.length < k) r = '0' + r; return r; };
		const at = (u, k) => ((s - s % u) / u) % k;
		return pad(y, 4) + '-' + pad(m, 2) + '-' + pad(d, 2) + 'T' + pad(at(3600000, 24), 2) + ':' + pad(at(60000, 60), 2) + ':' + pad(at(1000, 60), 2) + '.' + pad(at(1, 1000), 3) + 'Z';
	}
	toJSON() { return this.toISOString(); }
}`;

const GEN = `
class Gen$ {
	#k; #end = false; #on = false;
	constructor(start) { this.#k = start; }
	y$(v, k) { this.#k = k; return { value: v, done: false }; }
	e$(v) { this.#end = true; return { value: v, done: true }; }
	d$(xs, k) { const it = xs[Symbol.iterator](); const step = (v) => { const r = it.next(v); return r.done ? k(r.value) : this.y$(r.value, step); }; return step(undefined); }
	next(v) {
		if (this.#on) undefined();
		if (this.#end) return { value: undefined, done: true };
		this.#on = true;
		try { return this.#k(v); } catch (e) { this.#end = true; throw e; } finally { this.#on = false; }
	}
	return(v) { this.#end = true; return { value: v, done: true }; }
	throw(e) { this.#end = true; throw e; }
	[Symbol.iterator]() { return this; }
}`;

/** @param {any} node @returns {any[]} the nodes in it, in the order of the source */
const parts = (node) => Object.entries(node).flatMap(([k, v]) => (k === 'type' ? [] : Array.isArray(v) ? v : [v])).filter((x) => x && typeof x.type === 'string' && typeof x.start === 'number')
	.sort((a, b) => a.start - b.start).filter((x, i, xs) => i === 0 || x.start >= xs[i - 1].end);
const isFn = (/** @type {any} */ n) => /Function/.test(n.type);
/** Whether `test` holds for a node that belongs to the same function. @param {any} node @param {(n: any) => boolean} test @param {boolean} arrows go into arrow functions
 * @returns {boolean} */
const some = (node, test, arrows = false) => test(node) || (!(isFn(node) && !(arrows && node.type === 'ArrowFunctionExpression')) && !/^Class/.test(node.type) && parts(node).some((n) => some(n, test, arrows)));
const inBody = (/** @type {any} */ body, /** @type {(n: any) => boolean} */ test, arrows = false) => parts(body).some((n) => some(n, test, arrows));

class Lower {
	n = 0;
	/** @param {string} src @param {boolean} returns some constructor of the program returns a value */
	constructor(src, returns) { this.src = src; this.returns = returns; }
	id() { return `k${this.n++}$`; }

	/** The source of a node, with its parts lowered. `self`: `this` is that of a constructor of a class with a parent; `cls`: the open classes. @param {any} n @param {any} c @returns {string} */
	t(n, c) {
		if (isFn(n) && n.generator) return this.generator(n, c);
		if (n.type === 'ClassDeclaration' || n.type === 'ClassExpression') return this.class(n, c);
		if (isFn(n) && n.type !== 'ArrowFunctionExpression') return this.copy(n, { ...c, self: false, ret: false });
		if (n.type === 'ArrowFunctionExpression') return this.copy(n, { ...c, ret: false });
		if (n.type === 'ThisExpression' && c.self) return 'self$()';
		if (n.type === 'CallExpression' && n.callee.type === 'Super' && c.self) return `init$(super(${n.arguments.map((/** @type {any} */ a) => this.t(a, c)).join(', ')}))`;
		if (n.type === 'ReturnStatement' && c.ret) return `return ret$(${n.argument ? this.t(n.argument, c) : 'undefined'});`;
		if (n.type === 'BinaryExpression' && n.left.type === 'PrivateIdentifier') { this.owner(n.left.name, c).brand = true; return `((o$) => { if (typeof o$ !== 'object' && typeof o$ !== 'function' || o$ === null) undefined(); return o$.#b$ === true; })(${this.t(n.right, c)})`; }
		if (n.type === 'MemberExpression' && n.property.type === 'PrivateIdentifier' && n.object.type !== 'ThisExpression') {
			const o = this.owner(n.property.name, c);
			if (n.optional) throw new Error('not covered: ?.# ');
			if (!o.statics.has(n.property.name)) { o.brand = true; return `((o$) => { if (o$.#b$ !== true) undefined(); return o$; })(${this.t(n.object, c)}).#${n.property.name}`; }
		}
		return this.copy(n, c);
	}

	/** @param {any} n @param {any} c */
	copy(n, c) {
		let at = n.start, r = '';
		// the `*` of a generator method
		if (n.value?.generator && this.src[at] === '*') at++;
		for (const p of parts(n)) { r += this.src.slice(at, p.start) + this.t(p, c); at = p.end; }
		return r + this.src.slice(at, n.end);
	}

	/** The class that declares the private name. @param {string} x @param {any} c */
	owner(x, c) {
		const o = c.cls.findLast((/** @type {any} */ k) => k.names.has(x));
		if (!o) throw new Error(`no private name ${x}`);
		return o;
	}

	/** @param {any} n @param {any} c */
	class(n, c) {
		const priv = n.body.body.filter((/** @type {any} */ m) => m.key?.type === 'PrivateIdentifier');
		const own = { names: new Set(priv.map((/** @type {any} */ m) => m.key.name)), statics: new Set(priv.filter((/** @type {any} */ m) => m.static).map((/** @type {any} */ m) => m.key.name)), brand: false };
		const d = { ...c, self: false, ret: false, cls: [...c.cls, own] };
		const members = n.body.body.map((/** @type {any} */ m) => (m.kind === 'constructor' && n.superClass ? this.ctor(m, d) : this.t(m, d)));
		const head = this.src.slice(n.start, n.superClass ? n.superClass.start : n.body.start) + (n.superClass ? this.t(n.superClass, c) + ' ' : '');
		return `${head}{ ${own.brand ? '#b$ = true; ' : ''}${members.join('\n')} }`;
	}

	/** @param {any} m a constructor of a class with a parent @param {any} c */
	ctor(m, c) {
		const f = m.value, [first, ...rest] = f.body.body;
		const isSuper = (/** @type {any} */ n) => n.type === 'CallExpression' && n.callee.type === 'Super';
		const uses = (/** @type {any} */ n) => some(n, (x) => x.type === 'ThisExpression' || isSuper(x), true);
		const plain = first?.type === 'ExpressionStatement' && isSuper(first.expression) && !first.expression.arguments.some(uses) && !rest.some((/** @type {any} */ s) => some(s, isSuper, true)) &&
			!inBody(f.body, (x) => x.type === 'ReturnStatement');
		if (plain && !this.returns) return this.t(m, c);
		const d = { ...c, self: true, ret: true };
		return `constructor(${f.params.map((/** @type {any} */ p) => this.t(p, { ...c, self: false })).join(', ')}) {
			const s$ = { on: false, v: undefined };
			const ref$ = () => { t$; let t$ = 0; };
			const self$ = () => { if (!s$.on) ref$(); return s$.v; };
			const init$ = (v) => { if (s$.on) ref$(); s$.v = v; s$.on = true; return v; };
			const ret$ = (r) => { if (typeof r === 'object' && r !== null || typeof r === 'function') return r; if (r !== undefined) undefined(); return self$(); };
			${f.body.body.map((/** @type {any} */ s) => this.t(s, d)).join('\n')}
			return self$();
		}`;
	}

	// ---- generators ------------------------------------------------------------------------------

	/** @param {any} n @param {any} c */
	generator(n, c) {
		const d = { ...c, self: false, ret: false };
		const ps = n.params.map((/** @type {any} */ p) => this.t(p, d)).join(', ');
		const body = this.seq(n.body.body, d, { k: 'return g$.e$(undefined);', labels: {} });
		// a method has no `function` before its parameters
		const word = this.src.slice(n.start, n.start + 8) === 'function' ? `function ${n.id ? n.id.name : ''}` : '';
		return `${word}(${ps}) { const g$ = new Gen$(() => { ${body} }); return g$; }`;
	}

	/** Whether the statement needs no continuation: it has no `yield`, and does not leave a part that has one. @param {any} s */
	simple(s) {
		const leaves = (/** @type {any} */ n, /** @type {boolean} */ loop) => {
			if (n.type === 'YieldExpression' || n.type === 'ReturnStatement') return true;
			if (n.type === 'BreakStatement' || n.type === 'ContinueStatement') return !!n.label || !loop;
			if (isFn(n) || /^Class/.test(n.type)) return false;
			const l = loop || /^(For|While|DoWhile)/.test(n.type);
			return parts(n).some((x) => leaves(x, l));
		};
		return !leaves(s, false);
	}

	/** `yield` of `y`, and then `f` with the value that it gives. @param {any} y @param {any} c @param {(v: string) => string} f */
	yield(y, c, f) {
		if (y.argument && some(y.argument, (n) => n.type === 'YieldExpression')) throw new Error('not covered: yield in yield');
		const v = this.id();
		return `return g$.${y.delegate ? 'd$' : 'y$'}(${y.argument ? this.t(y.argument, c) : 'undefined'}, (${v}) => { ${f(v)} });`;
	}

	/** Statements that run in a generator and end with `return`; `x.k` is what follows. @param {any[]} ss @param {any} c @param {any} x @returns {string} */
	seq([s, ...ss], c, x) {
		if (!s) return x.k;
		const rest = () => this.seq(ss, c, x);
		if (this.simple(s)) return `${this.t(s, c)}\n${rest()}`;
		const isY = (/** @type {any} */ e) => e?.type === 'YieldExpression';
		const none = (/** @type {any} */ e) => { if (e && some(e, isY)) throw new Error('not covered: a yield in this place'); return e ? this.t(e, c) : ''; };
		switch (s.type) {
			case 'ExpressionStatement': {
				const e = s.expression;
				if (isY(e)) return this.yield(e, c, rest);
				if (e.type === 'AssignmentExpression' && e.operator === '=' && e.left.type === 'Identifier' && isY(e.right)) return this.yield(e.right, c, (v) => `${e.left.name} = ${v}; ${rest()}`);
				throw new Error('not covered: a yield in this place');
			}
			case 'VariableDeclaration': {
				const [d, ...ds] = s.declarations;
				const more = ds.length ? [{ ...s, declarations: ds }, ...ss] : ss;
				if (isY(d.init)) return this.yield(d.init, c, (v) => `${s.kind} ${none(d.id)} = ${v}; ${this.seq(more, c, x)}`);
				return `${s.kind} ${none(d)}; ${this.seq(more, c, x)}`;
			}
			case 'ReturnStatement': return isY(s.argument) ? this.yield(s.argument, c, (v) => `return g$.e$(${v});`) : `return g$.e$(${s.argument ? none(s.argument) : 'undefined'});`;
			case 'BreakStatement': return (s.label ? x.labels[s.label.name] : x.loop).out;
			case 'ContinueStatement': return (s.label ? x.labels[s.label.name] : x.loop).next;
		}
		// what follows is a function
		const k = this.id();
		return `const ${k} = () => { ${rest()} }; ${this.part(s, c, { ...x, k: `return ${k}();` }, none)}`;
	}

	/** @param {any} s @param {any} c @param {any} x @param {(e: any) => string} e @param {string[]} [names] its labels @returns {string} */
	part(s, c, x, e, names = []) {
		const l = this.id();
		const loop = (/** @type {string} */ next) => { const w = { out: x.k, next }; return { ...x, k: next, loop: w, labels: { ...x.labels, ...Object.fromEntries(names.map((n) => [n, w])) } }; };
		const again = `return ${l}();`;
		switch (s.type) {
			case 'BlockStatement': return `{ ${this.seq(s.body, c, x)} }`;
			case 'IfStatement': return `if (${e(s.test)}) { ${this.seq([s.consequent], c, x)} } else { ${s.alternate ? this.seq([s.alternate], c, x) : x.k} }`;
			case 'LabeledStatement': return this.part(s.body, c, x, e, [...names, s.label.name]);
			case 'WhileStatement': return `const ${l} = () => { if (!(${e(s.test)})) ${x.k} ${this.seq([s.body], c, loop(again))} }; ${again}`;
			case 'DoWhileStatement': { const t = this.id(); return `const ${t} = () => { if (${e(s.test)}) ${again} ${x.k} }; const ${l} = () => { ${this.seq([s.body], c, loop(`return ${t}();`))} }; ${again}`; }
			case 'ForStatement': {
				const u = this.id();
				return `{ ${s.init ? e(s.init).replace(/;?$/, ';') : ''} const ${u} = () => { ${s.update ? `${e(s.update)};` : ''} ${again} }; const ${l} = () => { ${s.test ? `if (!(${e(s.test)})) ${x.k}` : ''} ${this.seq([s.body], c, loop(`return ${u}();`))} }; ${again} }`;
			}
			case 'ForOfStatement': {
				const [it, r] = [this.id(), this.id()];
				const w = loop(again);
				w.loop.out = `if (${it}.return) ${it}.return(); ${x.k}`;
				return `const ${it} = (${e(s.right)})[Symbol.iterator](); const ${l} = () => { const ${r} = ${it}.next(); if (${r}.done) ${x.k} ${s.left.kind} ${this.src.slice(s.left.declarations[0].id.start, s.left.declarations[0].id.end)} = ${r}.value; ${this.seq([s.body], c, w)} }; ${again}`;
			}
			default: throw new Error(`not covered: ${s.type} with a yield`);
		}
	}
}

/** @param {string} src */
const tree = (src) => /** @type {any} */ (parse(src, { ecmaVersion: 'latest', sourceType: 'module', allowReturnOutsideFunction: true }));

/**
 * The same program in the language of lib/00-front-33-js.js.
 * @template {{ script: string, view: [string, string][], acts: string[] }} T
 * @param {T} t @returns {T}
 */
export function lower(t) {
	const all = [t.script, ...t.view.map(([, e]) => e), ...t.acts].join('\n');
	const pre = `${/\bDate\b/.test(all) ? DATE : ''}${/\byield\b/.test(all) ? GEN : ''}`;
	const ast = tree(t.script);
	const returns = (/** @type {any} */ n) => /** @type {boolean} */ ((n.kind === 'constructor' && inBody(n.value.body, (x) => x.type === 'ReturnStatement')) || parts(n).some(returns));
	const r = returns(ast);
	const go = (/** @type {string} */ src) => { const a = tree(src); return new Lower(src, r).copy(a, { cls: [], self: false, ret: false }); };
	// function declarations first: they exist before the statements run, and so the translator sees which names they use before their declaration
	const [fs, ss] = [true, false].map((b) => ast.body.filter((/** @type {any} */ s) => (s.type === 'FunctionDeclaration') === b).map((/** @type {any} */ s) => t.script.slice(s.start, s.end)));
	return { ...t, script: go(fs.join('\n')) + pre + '\n' + go(ss.join('\n')), view: t.view.map(([k, e]) => [k, go(`(${e});`).replace(/;$/, '')]), acts: t.acts.map(go) };
}
