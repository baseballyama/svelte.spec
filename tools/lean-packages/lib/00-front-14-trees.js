/**
 * The trees of the Svelte modules for `svelte-model svelte-module` (tools/lean-packages/00-front-14.js):
 * the converter of ESTree nodes to `Ts`, as in tools/lean-packages/03-scoping-09.js, and that of the items of a
 * module to `TStm` (formal/lean/SvelteStatic/Pkg00Front14Source.lean). Only the parser is taken from outside;
 * what is removed, rejected or translated is decided by the model.
 */
import { cpMap } from '../../lean-check/es.js';
import { moduleSideTable } from '../../lean-check/unified.js';
import { stripTypes } from '../../../tests/harness/compile.js';
import { JSParser, TSParser } from '../../../grammar/reference.js';

/** @type {Record<string, string>} */
const WRAPS = { TSAsExpression: 'as_', TSSatisfiesExpression: 'satisfies', TSNonNullExpression: 'nonNull', TSTypeAssertion: 'assertion', TSInstantiationExpression: 'instantiation' };
const TYPE_KEYS = ['typeParameters', 'typeArguments', 'superTypeParameters', 'superTypeArguments', 'implements', 'typeAnnotation', 'returnType'];
const SKIP = new Set(['type', 'start', 'end', 'loc', 'range', 'metadata', 'leadingComments', 'trailingComments', 'decorators', 'extra', ...TYPE_KEYS]);
const LEAVES = new Set(['ThisExpression', 'Super', 'MetaProperty', 'PrivateIdentifier', 'TemplateElement', 'EmptyStatement', 'DebuggerStatement', 'BreakStatement', 'ContinueStatement']);
const isNode = (/** @type {any} */ n) => n && typeof n === 'object' && typeof n.type === 'string';

/**
 * The converter of ESTree nodes with TypeScript syntax to `Ts`. With `evaluate`, the types of the generic nodes
 * also hold the operator or the property names, as the evaluator of the model reads them (`nodeShape`).
 * @param {Int32Array} cp @param {boolean} evaluate
 */
export function converter(cp, evaluate) {
	const sp = (/** @type {any} */ n) => ({ start: cp[n.start], stop: cp[n.end] });
	const ident = (/** @type {any} */ id) => ({ name: id.name, span: sp(id) });
	/** The leftmost name of an entity name. @param {any} n @returns {any} */
	const first = (n) => (n.type === 'TSQualifiedName' ? first(n.left) : n);

	/** A type, a type parameter, an entity name or a member of an interface (`Ty`). @param {any} n @returns {any} */
	function ty(n) {
		if (n.type === 'Identifier') {
			const name = { name: { name: n.name, sp: sp(n) } };
			return n.typeAnnotation ? { node: { type: 'Parameter', kids: [name, ty(n.typeAnnotation)], sp: sp(n) } } : name;
		}
		const kids = [];
		if (n.type === 'TSTypeQuery') {
			const q = first(n.exprName);
			if (q.type === 'Identifier') kids.push({ query: { name: q.name, sp: sp(q) } });
		}
		for (const k of Object.keys(n)) {
			if (['type', 'start', 'end', 'loc', 'range', 'extra'].includes(k) || (n.type === 'TSTypeQuery' && k === 'exprName')) continue;
			for (const c of [n[k]].flat()) if (isNode(c)) kids.push(ty(c));
		}
		return { node: { type: n.type, kids, sp: sp(n) } };
	}
	const tys = (/** @type {any} */ n) => TYPE_KEYS.flatMap((k) => [n[k]].flat().filter(isNode)).map(ty);
	const mods = (/** @type {any} */ n) => ({
		access: n.accessibility ? `${n.accessibility}_` : null,
		readonly: !!n.readonly,
		override: !!n.override,
		optional: !!n.optional,
		definite: !!n.definite,
		declare_: !!n.declare,
		abstract_: !!n.abstract
	});
	const literal = (/** @type {any} */ n) => {
		if (n.regex) return { regexp: { text: n.raw } };
		if (n.bigint !== undefined) return { bigint: { text: n.raw } };
		if (typeof n.value === 'string') return { string: { value: n.value } };
		if (typeof n.value === 'number') return { number: { text: n.raw } };
		if (typeof n.value === 'boolean') return { boolean: { value: n.value } };
		return 'null';
	};
	/** The key of a class member or member access (`Key`). @param {boolean} computed @param {any} k */
	const key = (computed, k) => {
		while (computed && WRAPS[k.type]) k = k.expression;
		if (k.type === 'Literal') return { literal: { s: String(k.value) } };
		if (computed) return 'computed';
		return k.type === 'PrivateIdentifier' ? { privateName: { n: `#${k.name}` } } : { name: { n: k.name } };
	};
	const opt = (/** @type {any} */ n) => (n ? [conv(n)] : []);
	/** The top-level statement of the instance script that is converted. @type {any} */
	let reactive = null;

	/** @param {any} n @returns {any} */
	function conv(n) {
		let t = bare(n);
		const binding = ['Identifier', 'ObjectPattern', 'ArrayPattern', 'RestElement', 'AssignmentPattern'].includes(n.type);
		if (binding && (n.typeAnnotation || n.optional)) {
			const end = n.typeAnnotation?.end ?? n.end;
			t = { typed: { target: t, mods: mods(n), tys: n.typeAnnotation ? [ty(n.typeAnnotation)] : [], sp: { start: cp[n.start], stop: cp[Math.max(end, n.end)] } } };
		}
		return n.decorators?.length ? { decorated: { decorators: n.decorators.map(decorator), target: t, sp: sp(n) } } : t;
	}
	const decorator = (/** @type {any} */ d) => ({ node: { type: 'Decorator', kids: [conv(d.expression)], tys: [], sp: sp(d) } });
	const signature = (/** @type {any} */ n) => ({ signature: { params: n.params.map(conv), tys: tys(n), sp: sp(n) } });
	const fn = (/** @type {any} */ n, /** @type {string} */ kind) => {
		if (evaluate && (n.async || n.generator)) throw new Error('an async or generator function, which the trees do not tell from others');
		return funcTree(n, kind);
	};
	const funcTree = (/** @type {any} */ n, /** @type {string} */ kind) => ({
		func: {
			kind,
			name: n.id ? [ident(n.id)] : [],
			params: n.params.map(conv),
			body: n.body.type === 'BlockStatement' ? n.body.body.map(conv) : [conv(n.body)],
			exprBody: n.body.type !== 'BlockStatement',
			tys: tys(n),
			sp: sp(n)
		}
	});
	/** @param {any} el */
	function member(el) {
		if (evaluate && (el.type === 'StaticBlock' || (el.computed && el.type === 'PropertyDefinition') || (el.kind === 'constructor' && el.value.body?.body.length))) throw new Error('a class member that the evaluator does not read');
		if (el.type === 'StaticBlock') return { staticBlock: { body: el.body.map(conv), sp: sp(el) } };
		if (el.type === 'TSIndexSignature') return { typeDecl: { kind: 'indexSignature', name: '', tys: [...el.parameters.map(ty), ...tys(el)], sp: sp(el) } };
		const common = { static: !!el.static, key: key(!!el.computed, el.key), keyExpr: el.computed ? [conv(el.key)] : [], mods: mods(el), sp: sp(el) };
		const t = el.type.endsWith('MethodDefinition')
			? { method: { kind: el.kind, fn: el.value.type === 'FunctionExpression' ? fn(el.value, 'expression') : signature(el.value), ...common } }
			: { field: { value: opt(el.value), accessor: !!el.accessor || el.type === 'AccessorProperty', tys: tys(el), ...common } };
		return el.decorators?.length ? { decorated: { decorators: el.decorators.map(decorator), target: t, sp: sp(el) } } : t;
	}
	/** @param {any} n */
	function generic(n) {
		let type = n.type;
		/** @type {any[]} */
		const kids = [];
		if (evaluate && n.type === 'ObjectExpression') {
			if (n.properties.some((/** @type {any} */ p) => p.type !== 'Property' || p.computed || p.method || p.kind !== 'init' || /[,:]/.test(p.key.name ?? p.key.value))) throw new Error('an object literal that the evaluator does not read');
			type += `:${n.properties.map((/** @type {any} */ p) => p.key.name ?? p.key.value).join(',')}`;
			kids.push(...n.properties.map((/** @type {any} */ p) => conv(p.value)));
		} else {
			if (evaluate && n.operator) type += `:${n.operator}`;
			for (const k of Object.keys(n)) if (!SKIP.has(k)) for (const c of [n[k]].flat()) if (isNode(c)) kids.push(conv(c));
		}
		return { node: { type, kids, tys: tys(n), sp: sp(n) } };
	}
	/** @param {any} n @returns {any} */
	function bare(n) {
		const s = sp(n);
		if (WRAPS[n.type]) return { wrap: { kind: WRAPS[n.type], operand: conv(n.expression), tys: tys(n), sp: s } };
		if (LEAVES.has(n.type)) return { leaf: { type: n.type, sp: s } };
		if (n.declare && n.type !== 'TSModuleDeclaration') return { declared: { decl: bare({ ...n, declare: false }), sp: s } };
		switch (n.type) {
			case 'Identifier':
				return { ident: { name: n.name, sp: s } };
			case 'Literal':
				return { lit: { lit: literal(n), sp: s } };
			case 'CallExpression':
				return { call: { callee: conv(n.callee), args: n.arguments.map(conv), optional: !!n.optional, tys: tys(n), sp: s } };
			case 'NewExpression':
				return { new: { callee: conv(n.callee), args: n.arguments.map(conv), tys: tys(n), sp: s } };
			case 'MemberExpression':
				return { member: { object: conv(n.object), property: n.computed ? [conv(n.property)] : [], key: key(!!n.computed, n.property), sp: s } };
			case 'AssignmentExpression':
				return { assign: { operator: n.operator, target: conv(n.left), value: conv(n.right), sp: s } };
			case 'UpdateExpression':
				if (evaluate && (n.prefix || n.operator !== '++')) throw new Error('an update that the evaluator does not read');
				return { update: { target: conv(n.argument), sp: s } };
			case 'AwaitExpression':
				return { await: { arg: conv(n.argument), sp: s } };
			case 'FunctionDeclaration':
				return fn(n, 'declaration');
			case 'FunctionExpression':
				return fn(n, 'expression');
			case 'ArrowFunctionExpression':
				return fn(n, 'arrow');
			case 'TSDeclareFunction':
				return signature(n);
			case 'ClassDeclaration':
			case 'ClassExpression':
				return { cls: { decl: n.type === 'ClassDeclaration', isAbstract: !!n.abstract, name: n.id ? [ident(n.id)] : [], superClass: opt(n.superClass), members: n.body.body.map(member), tys: tys(n), sp: s } };
			case 'TSParameterProperty':
				return { paramProp: { mods: mods(n), param: conv(n.parameter), sp: s } };
			case 'ObjectPattern':
				return { objectPat: { props: n.properties.map(conv), sp: s } };
			case 'ArrayPattern':
				return { arrayPat: { elems: n.elements.filter(Boolean).map(conv), sp: s } };
			case 'Property':
				return { property: { keyExpr: n.computed ? [conv(n.key)] : [], value: conv(n.value), sp: s } };
			case 'AssignmentPattern':
				return { defaultVal: { target: conv(n.left), value: conv(n.right), sp: s } };
			case 'RestElement':
			case 'SpreadElement':
				return { rest: { arg: conv(n.argument), sp: s } };
			case 'VariableDeclaration':
				return { varDecl: { kind: `${n.kind}_`, decls: n.declarations.map((/** @type {any} */ d) => ({ declarator: { target: conv(d.id), init: opt(d.init), sp: sp(d) } })), sp: s } };
			case 'BlockStatement':
				return { block: { body: n.body.map(conv), sp: s } };
			case 'ForStatement':
				return { forStmt: { head: [n.init, n.test, n.update].filter(Boolean).map(conv), body: conv(n.body), sp: s } };
			case 'ForInStatement':
			case 'ForOfStatement':
				return { forInOf: { isAwait: !!n.await, left: conv(n.left), right: conv(n.right), body: conv(n.body), sp: s } };
			case 'CatchClause':
				return { catchClause: { param: opt(n.param), body: n.body.body.map(conv), sp: s } };
			case 'SwitchStatement':
				return { switchStmt: { disc: conv(n.discriminant), cases: n.cases.map((/** @type {any} */ c) => ({ node: { type: 'SwitchCase', kids: [...opt(c.test), ...c.consequent.map(conv)], tys: [], sp: sp(c) } })), sp: s } };
			case 'LabeledStatement': {
				// as in tools/lean-check/es.js: only a statement of the instance script itself is a reactive statement
				const labeled = { labeled: { dollar: n.label.name === '$', body: conv(n.body), sp: s } };
				return n.label.name === '$' && n !== reactive ? { block: { body: [labeled], sp: s } } : labeled;
			}
			case 'ImportDeclaration':
				return {
					importDecl: {
						typeOnly: n.importKind === 'type',
						source: n.source.value,
						specs: n.specifiers.map((/** @type {any} */ x) => ({ typeOnly: x.importKind === 'type', imported: x.type === 'ImportSpecifier' && x.imported.type === 'Identifier' ? x.imported.name : null, local: ident(x.local) })),
						sp: s
					}
				};
			case 'ExportNamedDeclaration':
				if (n.declaration) return { exportDecl: { decl: conv(n.declaration), sp: s } };
				return {
					exportSpecs: {
						typeOnly: n.exportKind === 'type',
						source: n.source?.value ?? null,
						specs: n.specifiers.map((/** @type {any} */ x) => ({ typeOnly: x.exportKind === 'type', local: ident(x.local), exported: x.exported.name })),
						sp: s
					}
				};
			case 'ExportAllDeclaration':
				return { exportAll: { typeOnly: n.exportKind === 'type', alias: n.exported?.name ?? null, source: n.source.value, sp: s } };
			case 'TSInterfaceDeclaration':
				return { typeDecl: { kind: 'interface', name: n.id.name, tys: [n.typeParameters, ...(n.extends ?? []), n.body].filter(isNode).map(ty), sp: s } };
			case 'TSTypeAliasDeclaration':
				return { typeDecl: { kind: 'alias', name: n.id.name, tys: tys(n), sp: s } };
			case 'TSEnumDeclaration':
				return { enum: { name: ident(n.id), inits: n.members.flatMap((/** @type {any} */ m) => opt(m.initializer)), sp: s } };
			case 'TSModuleDeclaration':
				return { ns: { declare_: !!n.declare, body: !n.body ? [] : n.body.type === 'TSModuleBlock' ? n.body.body.map(conv) : [conv(n.body)], sp: s } };
			default:
				if (n.type.startsWith('TS')) throw new Error(`no tree for ${n.type}`);
				return generic(n);
		}
	}
	return {
		conv,
		instanceStatement: (/** @type {any} */ n) => {
			reactive = n;
			return conv(n);
		},
		sp
	};
}


/** The parsers without the early error for the export of an undeclared name, which the model finds. @param {any} P */
const lenient = (P) => P.extend((/** @type {any} */ B) => class extends B { checkLocalExport() {} });
const Parsers = { js: lenient(JSParser), ts: lenient(TSParser) };

/**
 * A file of the input of `svelte-module`. The span and the side table are facts of the text without types.
 * @param {string} name @param {string} text @param {boolean} evaluate
 */
export async function moduleFile(name, text, evaluate) {
	const ts = name.endsWith('.ts');
	const program = Parsers[ts ? 'ts' : 'js'].parse(text, { ecmaVersion: 'latest', sourceType: 'module', locations: ts });
	const { conv, sp } = converter(cpMap(text), evaluate);
	const ident = (/** @type {any} */ id) => ({ name: id.name, span: sp(id) });
	const word = (/** @type {any} */ n) => n.name ?? n.value;
	const stms = program.body.map((/** @type {any} */ n) => {
		const marked = (/** @type {'importKind' | 'exportKind'} */ k, /** @type {any} */ stm) => ({ typeOnly: n[k] === 'type', marks: (n.specifiers ?? []).map((/** @type {any} */ s) => s[k] === 'type'), stm });
		switch (n.type) {
			case 'ImportDeclaration':
				return marked('importKind', {
					importDecl: {
						source: n.source.value,
						specs: n.specifiers.map((/** @type {any} */ s) => [
							s.type === 'ImportNamespaceSpecifier' ? 'namespace_' : s.type === 'ImportDefaultSpecifier' ? 'default_' : { name: { n: word(s.imported), quoted: s.imported.type === 'Literal' } },
							ident(s.local)
						]),
						sp: sp(n)
					}
				});
			case 'ExportAllDeclaration':
				return marked('exportKind', { exportStar: { source: n.source.value, alias: n.exported ? word(n.exported) : null, sp: sp(n) } });
			case 'ExportNamedDeclaration':
				if (n.declaration) return { typeOnly: false, marks: [], stm: { exported: { a: conv(n.declaration) } } };
				return marked(
					'exportKind',
					n.source
						? { exportFrom: { source: n.source.value, specs: n.specifiers.map((/** @type {any} */ s) => [word(s.local), word(s.exported)]), sp: sp(n) } }
						: { exportList: { specs: n.specifiers.map((/** @type {any} */ s) => [ident(s.local), [word(s.exported), sp(s)]]), sp: sp(n) } }
				);
			case 'ExportDefaultDeclaration':
				return { typeOnly: false, marks: [], stm: { exportDefault: { a: conv(n.declaration) } } };
			default:
				return { typeOnly: false, marks: [], stm: { plain: { a: conv(n) } } };
		}
	});
	let side = {};
	try {
		side = await moduleSideTable(ts ? stripTypes(text, name) : text);
	} catch {
		// the export of an undeclared name, or syntax that is not erasable: the model does not read the table
	}
	return { name, stms, span: sp(program), side };
}

/** The tree of an expression statement `text`. @param {string} text */
export function expressionTree(text) {
	const [n] = Parsers.js.parse(text, { ecmaVersion: 'latest', sourceType: 'module' }).body;
	return converter(cpMap(text), true).conv(n.expression);
}
