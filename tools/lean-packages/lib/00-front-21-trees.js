/**
 * The whole ECMAScript syntax trees of the Svelte modules for `svelte-model pkg-00-front-21`
 * (tools/lean-packages/00-front-21.js): the converter of ESTree nodes to `J`
 * (formal/lean/SvelteRender/Pkg00Front21.lean) and of the items of a module to `Stm J`, and, for a `.svelte.ts` module, to
 * `TJ` and `TItem` (Pkg00Front21Types.lean), where the model removes the types. Only syntax is
 * converted; the names of NamedEvaluation (ECMA-262 8.4) are syntax, too: the model gets them with the functions.
 */
import { cpMap } from '../../lean-check/es.js';
import { moduleSideTable } from '../../lean-check/unified.js';
import { stripTypes } from '../../../tests/harness/compile.js';
import { JSParser, TSParser } from '../../../grammar/reference.js';
import { converter as typeConverter, moduleFile } from './00-front-14-trees.js';

/** The wrappers of expressions of TypeScript (sec-typescript-erasure). */
const WRAPPERS = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression']);
/** The operand of the wrappers. @param {any} n @returns {any} */
const bare = (n) => (n && WRAPPERS.has(n.type) ? bare(n.expression) : n);
/** The trees of `Ts` that are kept as they are in `TJ`: no evaluation reads them. */
const TYPES = ['typeDecl', 'declared', 'signature', 'enum', 'ns'];

const LOGICAL = { '&&': 'and', '||': 'or', '??': 'nullish' };

/**
 * The converter to `J`, or, with `types`, the converter of a node to `Ts`, to `TJ`.
 * @param {Int32Array} cp @param {((n: any) => any) | null} types
 */
function converter(cp, types) {
	const sp = (/** @type {any} */ n) => ({ start: cp[n.start], stop: cp[n.end] });
	const ident = (/** @type {any} */ id) => (id ? { name: id.name, span: sp(id) } : null);
	const one = (/** @type {any} */ n, name = '') => (n ? [conv(n, name)] : []);
	const all = (/** @type {any[]} */ ns) => ns.map((n) => conv(n));
	const literal = (/** @type {any} */ n) => {
		if (n.regex) return { regexp: { text: n.raw } };
		if (n.bigint !== undefined && n.bigint !== null) return { bigint: { text: n.raw } };
		if (typeof n.value === 'string') return { string: { value: n.value } };
		if (typeof n.value === 'number') return { number: { text: n.raw } };
		if (typeof n.value === 'boolean') return { boolean: { value: n.value } };
		return 'null';
	};
	const key = (/** @type {boolean} */ computed, /** @type {any} */ k) => {
		if (k.type === 'Literal') return { literal: { s: String(k.value) } };
		if (computed) return 'computed';
		return k.type === 'PrivateIdentifier' ? { privateName: { n: `#${k.name}` } } : { name: { n: k.name } };
	};
	/** The name that a key gives to an anonymous function. @param {any} p */
	const keyName = (p) => (p.computed && p.key.type !== 'Literal' ? '' : p.key.type === 'PrivateIdentifier' ? `#${p.key.name}` : String(p.key.name ?? p.key.value));
	const anonymous = (/** @type {any} */ v, n = bare(v)) => !!n && (n.type === 'ArrowFunctionExpression' || ((n.type === 'FunctionExpression' || n.type === 'ClassExpression') && !n.id));
	/** The elements of an array literal, an array pattern or a parameter list. @param {any} n @param {any[]} es */
	const elems = (n, es) => es.map((e) => (e ? conv(e) : { hole: { sp: sp(n) } }));
	/** @param {any} n @param {string} kind @param {string} name */
	const fn = (n, kind, name) => {
		const typed = types?.(n);
		if (typed?.signature) return typed;
		const params = n.params.filter((/** @type {any} */ p) => !(p.type === 'Identifier' && p.name === 'this'));
		const at = params.findIndex((/** @type {any} */ p) => p.type === 'AssignmentPattern' || p.type === 'RestElement');
		const exprBody = n.body.type !== 'BlockStatement';
		return {
			func: {
				fi: { kind, id: ident(n.id), name: n.id?.name ?? name, len: at < 0 ? params.length : at, exprBody, async: !!n.async, gen: !!n.generator },
				params: all(typed ? n.params : params),
				body: exprBody ? [conv(n.body)] : all(n.body.body),
				...(typed && { tys: typed.func.tys }),
				sp: sp(n)
			}
		};
	};
	/** @param {any} el @param {any} typed the member in `Ts` */
	const member = (el, typed) => {
		if (typed?.typeDecl) return typed;
		if (typed?.decorated) return { decorated: { ds: typed.decorated.decorators, t: member(el, typed.decorated.target), sp: sp(el) } };
		if (el.type === 'StaticBlock') return { staticBlock: { body: all(el.body), sp: sp(el) } };
		const { mods, accessor, tys } = typed?.method ?? typed?.field ?? {};
		const common = { ...(typed && { mods, accessor, tys }), static: !!el.static, key: key(!!el.computed, el.key), keyExpr: el.computed ? one(el.key) : [], sp: sp(el) };
		const name = keyName(el);
		if (el.type.endsWith('MethodDefinition')) {
			const prefix = el.kind === 'get' || el.kind === 'set' ? `${el.kind} ` : '';
			return { method: { kind: el.kind, fn: typed?.method.fn.signature ? typed.method.fn : fn(el.value, 'expression', prefix + name), ...common } };
		}
		return { field: { value: one(el.value, name), anon: el.computed && anonymous(el.value), ...common } };
	};
	/** The head of a `for`-`in` or `for`-`of` statement. @param {any} left */
	const head = (left) =>
		left.type === 'VariableDeclaration'
			? { head: { kind: `${left.kind}_`, sp: sp(left), dsp: sp(left.declarations[0]) }, l: conv(left.declarations[0].id) }
			: { head: null, l: conv(left) };

	/** @param {any} n @param {string} [name] the name of NamedEvaluation @returns {any} */
	function conv(n, name = '') {
		if (!types) return tree(n, name);
		const t = types(n);
		if (TYPES.some((k) => t[k])) return t;
		const { decorated } = t;
		const { typed } = decorated?.target ?? t;
		let j = tree(n, name);
		if (typed) j = { typed: { t: j, mods: typed.mods, tys: typed.tys, sp: typed.sp } };
		return decorated ? { decorated: { ds: decorated.decorators, t: j, sp: decorated.sp } } : j;
	}
	/** The type arguments of a node. @param {any} n @param {'call' | 'new' | 'node' | 'cls'} k */
	const typeArgs = (n, k) => {
		if (!types) return {};
		const t = types(n);
		return { tys: (t.decorated?.target ?? t)[k].tys };
	};

	/** @param {any} n @param {string} name @returns {any} */
	function tree(n, name) {
		if (WRAPPERS.has(n.type)) {
			if (!types) throw new Error(`TypeScript syntax: ${n.type}`);
			const { kind, tys, sp } = types(n).wrap;
			return { wrap: { kind, e: conv(n.expression, name), tys, sp } };
		}
		const s = sp(n);
		switch (n.type) {
			case 'Identifier':
				return { ident: { n: n.name, sp: s } };
			case 'Literal':
				return { lit: { l: literal(n), sp: s } };
			case 'ThisExpression':
				return { this: { sp: s } };
			case 'MetaProperty':
				return n.meta.name === 'new' ? { newTarget: { sp: s } } : { importMeta: { sp: s } };
			case 'TemplateLiteral':
				return { template: { quasis: quasis(n), exprs: all(n.expressions), sp: s } };
			case 'TSParameterProperty': {
				const p = types?.(n);
				return { paramProp: { mods: (p.decorated?.target ?? p).paramProp.mods, t: conv(n.parameter), sp: s } };
			}
			case 'TaggedTemplateExpression':
				return { tagged: { ...typeArgs(n, 'node'), tag: conv(n.tag), quasis: quasis(n.quasi), exprs: all(n.quasi.expressions), tsp: sp(n.quasi), sp: s } };
			case 'ArrayExpression':
				return { array: { elems: elems(n, n.elements), sp: s } };
			case 'SpreadElement':
				return { spread: { e: conv(n.argument), sp: s } };
			case 'ObjectExpression':
				return { object: { props: all(n.properties), sp: s } };
			case 'Property': {
				const proto = !n.computed && !n.shorthand && !n.method && n.kind === 'init' && (n.key.name ?? n.key.value) === '__proto__';
				const kind = proto ? 'proto' : n.method ? 'method' : n.kind;
				const own = keyName(n);
				const value = n.value.type === 'FunctionExpression' && !n.value.id ? fn(n.value, 'expression', n.kind === 'init' ? own : `${n.kind} ${own}`) : conv(n.value, proto ? '' : own);
				return { prop: { kind, key: key(n.computed, n.key), keyExpr: n.computed ? one(n.key) : [], value, anon: n.computed && anonymous(n.value), sp: s } };
			}
			case 'FunctionDeclaration':
				return fn(n, 'declaration', name);
			case 'FunctionExpression':
				return fn(n, 'expression', name);
			case 'ArrowFunctionExpression':
				return fn(n, 'arrow', name);
			case 'ClassDeclaration':
			case 'ClassExpression': {
				const t = types?.(n);
				const cls = (t?.decorated?.target ?? t)?.cls;
				return { cls: { ...(cls && { isAbstract: cls.isAbstract, tys: cls.tys }), decl: n.type === 'ClassDeclaration', id: ident(n.id), inferred: n.id?.name ?? name, super: one(n.superClass), members: n.body.body.map((/** @type {any} */ el, /** @type {number} */ i) => member(el, cls?.members[i])), sp: s } };
			}
			case 'UnaryExpression':
				return { unary: { op: n.operator, e: conv(n.argument), sp: s } };
			case 'UpdateExpression':
				return { update: { inc: n.operator === '++', pre: n.prefix, t: conv(n.argument), sp: s } };
			case 'BinaryExpression':
				if (n.left.type === 'PrivateIdentifier') return { privIn: { n: `#${n.left.name}`, e: conv(n.right), nsp: sp(n.left), sp: s } };
				return { binary: { op: n.operator, a: conv(n.left), b: conv(n.right), sp: s } };
			case 'LogicalExpression':
				return { logical: { op: LOGICAL[/** @type {'&&'} */ (n.operator)], a: conv(n.left), b: conv(n.right), sp: s } };
			case 'AssignmentExpression': {
				const base = n.operator.slice(0, -1);
				const logic = LOGICAL[/** @type {'&&'} */ (base)];
				const op = base === '' ? 'eq' : logic ? { logic: { op: logic } } : { arith: { op: base } };
				const left = bare(n.left);
				const own = left.type === 'Identifier' && (base === '' || logic) ? left.name : '';
				return { assign: { op, checked: false, t: conv(n.left), v: conv(n.right, own), sp: s } };
			}
			case 'ConditionalExpression':
				return { cond: { c: conv(n.test), a: conv(n.consequent), b: conv(n.alternate), sp: s } };
			case 'CallExpression':
				if (n.callee.type === 'Super') return { superCall: { args: all(n.arguments), ssp: sp(n.callee), sp: s } };
				return { call: { ...typeArgs(n, 'call'), f: conv(n.callee), args: all(n.arguments), opt: !!n.optional, sp: s } };
			case 'NewExpression':
				return { new: { ...typeArgs(n, 'new'), f: conv(n.callee), args: all(n.arguments), sp: s } };
			case 'MemberExpression': {
				const common = { key: key(n.computed, n.property), keyExpr: n.computed ? one(n.property) : [], sp: s };
				if (n.object.type === 'Super') return { superMember: { ...common, ssp: sp(n.object) } };
				return { member: { o: conv(n.object), opt: !!n.optional, ...common } };
			}
			case 'ChainExpression':
				return { chain: { e: conv(n.expression), sp: s } };
			case 'ParenthesizedExpression':
				return conv(n.expression);
			case 'SequenceExpression':
				return { seq: { es: all(n.expressions), sp: s } };
			case 'YieldExpression':
				return { yield: { delegate: n.delegate, e: one(n.argument), sp: s } };
			case 'AwaitExpression':
				return { await: { e: conv(n.argument), sp: s } };
			case 'ImportExpression':
				return { importCall: { args: [conv(n.source), ...one(n.options)], sp: s } };
			case 'ObjectPattern':
				return {
					objPat: {
						ps: n.properties.map((/** @type {any} */ p) =>
							p.type === 'RestElement' ? conv(p) : { patProp: { key: key(p.computed, p.key), keyExpr: p.computed ? one(p.key) : [], t: conv(p.value), sp: sp(p) } }
						),
						sp: s
					}
				};
			case 'ArrayPattern':
				return { arrPat: { es: elems(n, n.elements), sp: s } };
			case 'AssignmentPattern':
				return { defVal: { t: conv(n.left), v: conv(n.right, n.left.type === 'Identifier' ? n.left.name : ''), sp: s } };
			case 'RestElement':
				return { rest: { t: conv(n.argument), sp: s } };
			case 'ExpressionStatement':
				return { expr: { e: conv(n.expression), sp: s } };
			case 'VariableDeclaration':
				return {
					varDecl: {
						kind: `${n.kind}_`,
						ds: n.declarations.map((/** @type {any} */ d) => ({ declarator: { kind: `${n.kind}_`, t: conv(d.id), init: one(d.init, d.id.type === 'Identifier' ? d.id.name : ''), sp: sp(d) } })),
						sp: s
					}
				};
			case 'BlockStatement':
				return { block: { body: all(n.body), sp: s } };
			case 'IfStatement':
				return { ifS: { c: conv(n.test), a: conv(n.consequent), b: one(n.alternate), sp: s } };
			case 'ForStatement':
				return { forS: { init: one(n.init), test: one(n.test), update: one(n.update), body: conv(n.body), sp: s } };
			case 'ForInStatement':
				return { forIn: { ...head(n.left), r: conv(n.right), body: conv(n.body), sp: s } };
			case 'ForOfStatement':
				return { forOf: { await: !!n.await, ...head(n.left), r: conv(n.right), body: conv(n.body), sp: s } };
			case 'WhileStatement':
				return { whileS: { c: conv(n.test), body: conv(n.body), sp: s } };
			case 'DoWhileStatement':
				return { doWhile: { body: conv(n.body), c: conv(n.test), sp: s } };
			case 'ReturnStatement':
				return { ret: { e: one(n.argument), sp: s } };
			case 'BreakStatement':
				return { brk: { label: n.label?.name ?? null, sp: s } };
			case 'ContinueStatement':
				return { cont: { label: n.label?.name ?? null, sp: s } };
			case 'ThrowStatement':
				return { throw: { e: conv(n.argument), sp: s } };
			case 'TryStatement': {
				const none = { start: 0, stop: 0 };
				const h = n.handler;
				const f = n.finalizer;
				return {
					tryS: {
						body: all(n.block.body), bsp: sp(n.block), caught: !!h, param: one(h?.param), handler: h ? all(h.body.body) : [], csp: h ? sp(h) : none,
						hasFinal: !!f, final: f ? all(f.body) : [], fsp: f ? sp(f) : none, sp: s
					}
				};
			}
			case 'SwitchStatement':
				return { switch: { d: conv(n.discriminant), cases: n.cases.map((/** @type {any} */ c) => ({ case: { test: one(c.test), body: all(c.consequent), sp: sp(c) } })), sp: s } };
			case 'LabeledStatement':
				return { labeled: { l: n.label.name, body: conv(n.body), sp: s } };
			case 'EmptyStatement':
				return { empty: { sp: s } };
			case 'DebuggerStatement':
				return { debugger: { sp: s } };
			default:
				throw new Error(`no tree for ${n.type}`);
		}
	}
	const quasis = (/** @type {any} */ n) => n.quasis.map((/** @type {any} */ q) => ({ cooked: q.value.cooked ?? null, raw: q.value.raw, sp: sp(q) }));
	return { conv, sp, ident };
}

/** The export of an undeclared name is found by the model. */
const lenient = (/** @type {any} */ P) => P.extend((/** @type {any} */ B) => class extends B { checkLocalExport() {} });
const Parsers = { js: lenient(JSParser), ts: lenient(TSParser) };

/**
 * A module of the input of `pkg-00-front-21`: `stms` are its items; for a `.svelte.ts` module, `typed` are its items with their types,
 * and `ts` those of the converter of package 00-front-14, with which the model compares what it makes of `typed`.
 * @param {string} name the specifier with which the other modules import it @param {string} file @param {string} source
 */
export async function moduleTree(name, file, source) {
	const ts = file.endsWith('.ts');
	const program = Parsers[ts ? 'ts' : 'js'].parse(source, { ecmaVersion: 'latest', sourceType: 'module', locations: ts });
	const cp = cpMap(source);
	const { conv, sp, ident } = converter(cp, ts ? typeConverter(cp, false).conv : null);
	const word = (/** @type {any} */ n) => n.name ?? n.value;
	const items = program.body.map((/** @type {any} */ n) => {
		switch (n.type) {
			case 'ImportDeclaration':
				return {
					importDecl: {
						source: n.source.value,
						specs: n.specifiers.map((/** @type {any} */ s) => [
							s.type === 'ImportNamespaceSpecifier' ? 'namespace_' : s.type === 'ImportDefaultSpecifier' ? 'default_' : { name: { n: word(s.imported), quoted: s.imported.type === 'Literal' } },
							ident(s.local)
						]),
						sp: sp(n)
					}
				};
			case 'ExportAllDeclaration':
				return { exportStar: { source: n.source.value, alias: n.exported ? word(n.exported) : null, sp: sp(n) } };
			case 'ExportNamedDeclaration':
				if (n.declaration) return { exported: { a: conv(n.declaration) } };
				return n.source
					? { exportFrom: { source: n.source.value, specs: n.specifiers.map((/** @type {any} */ s) => [word(s.local), word(s.exported)]), sp: sp(n) } }
					: { exportList: { specs: n.specifiers.map((/** @type {any} */ s) => [ident(s.local), [word(s.exported), sp(s)]]), sp: sp(n) } };
			case 'ExportDefaultDeclaration':
				return { exportDefault: { a: conv(n.declaration, 'default') } };
			default:
				return { plain: { a: conv(n) } };
		}
	});
	const side = await moduleSideTable(ts ? stripTypes(source, file) : source);
	const attrs = program.body
		.filter((/** @type {any} */ n) => n.attributes?.length)
		.map((/** @type {any} */ n) => [sp(n), n.attributes.map((/** @type {any} */ a) => [word(a.key), a.value.value])]);
	const module = { name, span: sp(program), side, attrs };
	if (!ts) return { ...module, stms: items };
	const types = (await moduleFile(file, source, false)).stms;
	return { ...module, ts: types, typed: items.map((/** @type {any} */ stm, /** @type {number} */ i) => ({ typeOnly: types[i].typeOnly, marks: types[i].marks, stm })) };
}
