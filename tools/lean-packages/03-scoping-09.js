#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-09) for the early errors and the
 * erasure of TypeScript (sec-typescript-early-errors, sec-typescript-erasure) from the Lean model:
 * `svelte-model typescript` (formal/lean/SvelteStatic/Pkg03Scoping09*.lean, Annex D.5), the
 * definitions that the theorems of the package are about.
 *
 * - invalid-*: enums, parameter properties, decorators, accessors and namespaces with values, at positions of
 *   the scripts and of the template (ts.invalid.*); accepted-*: near misses; position-*: one of them at every kind
 *   of template position;
 * - names-*: identifiers in type positions, and the same names as values; targets-*: assignments to wrapped
 *   targets (ts.erase.static);
 * - run-*: programs whose rendered values and output are those of the evaluator of the model on the erased
 *   program (ts.erase.expressions, ts.erase.annotations, ts.erase.declarations);
 * - modules-*: the modules that the erased program loads (ts.erase.imports).
 *
 * The syntax trees are those of `svelte/compiler` `parse`: only the parser is taken from the reference. This
 * script writes them as the trees `Ts` of the model, with every type, modifier and wrapper; what is removed, and what
 * is an error, is decided by the model.
 *
 * Not generated, because the reference has a defect listed in Annex F: `override` alone on a constructor
 * parameter, overload signatures of methods and constructors, abstract property declarations, index signatures of classes,
 * namespaces with a dotted name, and `declare namespace` with declarations of values other than functions. Not generated
 * either: `export declare enum`, which the reference accepts, and `export {} from`, whose module the reference
 * does not load with TypeScript and loads without it.
 *
 *   node tools/lean-packages/03-scoping-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { cpMap, esGroups } from '../lean-check/es.js';
import { sideTable } from '../lean-check/unified.js';
import { BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-03-scoping-09';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const check = process.argv.includes('--check');
const WARNINGS = warningCodes(ROOT);

// ---- the trees `Ts` ----------------------------------------------------------------------------------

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
function converter(cp, evaluate) {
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
	const fn = (/** @type {any} */ n, /** @type {string} */ kind) => ({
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
			if (n.properties.some((/** @type {any} */ p) => p.type !== 'Property' || p.computed || p.kind !== 'init')) throw new Error('an object literal that the evaluator does not read');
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

/** Whether a script node is the module script. */
const isScriptModule = (/** @type {any} */ s) => s.context === 'module';
const PLACES = { module: 'moduleScript', instance: 'instanceScript', template: 'template' };

/**
 * The groups of trees of a component (`TGroup`): those of `esGroups` (tools/lean-check/es.js), with the same
 * spans and places, whose roots are the trees as they are written.
 * @param {string} source
 */
function tsGroups(source) {
	const ast = parse(source, { modern: true });
	const { conv, instanceStatement, sp } = converter(cpMap(source), false);
	/** Every ESTree node of the template, by its span. @type {Map<string, any[]>} */
	const nodes = new Map();
	const at = (/** @type {any} */ s) => `${s.start}:${s.stop}`;
	(function visit(/** @type {any} */ n) {
		if (Array.isArray(n)) return n.forEach(visit);
		if (!isNode(n)) return;
		const k = at(sp(n));
		nodes.set(k, [...(nodes.get(k) ?? []), n]);
		for (const key of Object.keys(n)) if (key !== 'metadata') visit(n[key]);
	})([ast.fragment, ast.options?.attributes ?? []]);
	/** The parameter lists of the snippets, by the span of the list. @type {Map<string, any>} */
	const lists = new Map();
	for (const n of [...nodes.values()].flat()) if (n.type === 'SnippetBlock' && n.parameters.length) lists.set(at({ start: sp(n.parameters[0]).start, stop: sp(n.parameters.at(-1)).stop }), n.parameters);
	const find = (/** @type {any} */ span, /** @type {(n: any) => boolean} */ f) => {
		const n = (nodes.get(at(span)) ?? []).find(f);
		if (!n) throw new Error(`no node at ${at(span)}`);
		return n;
	};
	return esGroups(source).map((/** @type {any} */ g) => {
		const place = /** @type {any} */ (PLACES)[g.place];
		if (g.place !== 'template') {
			const s = g.place === 'module' ? ast.module : ast.instance;
			return { roots: /** @type {any} */ (s).content.body.map(isScriptModule(s) ? conv : instanceStatement), span: g.span, place };
		}
		const root = g.roots[0];
		/** @type {any} */
		let t;
		if (root.func?.kind === 'arrow' && root.func.exprBody === false && at(root.func.sp) === at(g.span) && root.func.body.length === 0 && lists.has(at(g.span))) {
			t = { func: { kind: 'arrow', name: [], params: lists.get(at(g.span)).map(conv), body: [], exprBody: false, tys: [], sp: g.span } };
		} else if (root.varDecl && at(root.varDecl.decls[0].declarator.sp) === at(g.span)) {
			const p = find(g.span, (n) => ['Identifier', 'ObjectPattern', 'ArrayPattern'].includes(n.type));
			t = { varDecl: { kind: root.varDecl.kind, decls: [{ declarator: { target: conv(p), init: [], sp: g.span } }], sp: g.span } };
		} else t = conv(find(g.span, (n) => /Expression$|^Identifier$|^Literal$|Declaration$/.test(n.type)));
		return { roots: [t], span: g.span, place };
	});
}

/** The input of `typescript` for a component. @param {string} source @param {any} co */
function staticInput(source, co) {
	const input = codesInput(convert(source, co), source, co, { filename: '/main.svelte', warnings: WARNINGS });
	return { ...input, ts: tsGroups(source), side: sideTable(source) };
}

/** Run the model. @param {any[]} inputs @returns {any[]} */
function model(inputs) {
	const res = spawnSync(BIN, ['typescript'], { cwd: ROOT, input: JSON.stringify(inputs), maxBuffer: 1 << 28, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`svelte-model typescript: ${res.stderr?.slice(0, 1000)} ${res.stdout?.slice(0, 1000)}`);
	return JSON.parse(res.stdout);
}

// ---- output ------------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
let count = 0;
/** @param {string} name @param {Record<string, string>} sources @param {string} body the fields of the test */
function emit(name, sources, body) {
	if (files.has(`${name}/test.js`)) throw new Error(`two cases have the name ${name}`);
	for (const [f, text] of Object.entries(sources)) files.set(`${name}/${f}`, text);
	files.set(
		`${name}/test.js`,
		`// Generated by tools/lean-packages/03-scoping-09.js from the Lean model
// (formal/lean/SvelteStatic/Pkg03Scoping09*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
${body}
});
`
	);
	count++;
}
const header = (/** @type {string[]} */ spec, /** @type {string} */ description) => `\tspec: ${JSON.stringify(spec)},\n\tdescription: ${JSON.stringify(`${description} (generated from the Lean model)`)},`;

// ---- the static cases --------------------------------------------------------------------------------

/** @type {{ name: string, spec: string[], description: string, source: string, co: any, want: string | null }[]} */
const statics = [];
/**
 * A case with the code that is expected (null: accepted). The code of the test is that of the model; the script
 * stops if it is another one.
 * @param {string} name @param {string[]} spec @param {string | null} want @param {string} description @param {string} source @param {any} [co]
 */
const add = (name, spec, want, description, source, co = {}) => void statics.push({ name, spec, description, source, co, want });
const indent = (/** @type {string} */ s) => s.split('\n').map((l) => (l ? `\t${l}` : l)).join('\n');
const instance = (/** @type {string} */ s) => `<script lang="ts">\n${indent(s)}\n</script>\n`;
const moduleScript = (/** @type {string} */ s) => `<script module lang="ts">\n${indent(s)}\n</script>\n`;
/** A program inside a function of a template expression. */
const template = (/** @type {string} */ s) => `<script lang="ts">\n\tlet n: number = 1;\n</script>\n\n<p title={(() => {\n${indent(s)}\n\treturn 'x';\n})()}>{n}</p>\n`;
const TS = 'typescript_invalid_feature';

const ENUM = ['ts.invalid.enum'];
add('invalid-enum-exported', ENUM, TS, 'an exported enum in the module script', moduleScript('export enum E {\n\tA,\n\tB = 2\n}'));
add('invalid-enum-const-in-method', ENUM, TS, 'a const enum in a method of a class', instance('class C {\n\tm() {\n\t\tconst enum E {\n\t\t\tA = 1\n\t\t}\n\t\treturn E.A;\n\t}\n}'));
add('invalid-enum-in-block', ENUM, TS, 'an enum in a block of a function of the template', template('{\n\tenum E {\n\t\tA\n\t}\n}'));
add('invalid-enum-in-namespace', ENUM, TS, 'a declare enum in a namespace without declare', instance('namespace N {\n\tdeclare enum E {\n\t\tA\n\t}\n}'));

const PARAM = ['ts.invalid.parameter-property'];
/** @type {Array<[string, string, string]>} */
const PARAMS = [
	['public-override', 'public override x: number', 'public override'],
	['private-readonly', 'private readonly x: number', 'private readonly'],
	['protected-optional', 'protected x?: number', 'protected, optional'],
	['readonly-default', 'readonly x: number = 1', 'readonly, with a default value'],
	['second', 'a: number, private b: string', 'private, on the second parameter']
];
for (const [k, p, d] of PARAMS) add(`invalid-param-${k}`, PARAM, TS, `a parameter property of a constructor: ${d}`, instance(`class B {}\nclass C extends B {\n\tconstructor(${p}) {\n\t\tsuper();\n\t}\n}`));
add('invalid-param-expression', PARAM, TS, 'a parameter property of a class expression in the template', template('const C = class {\n\tconstructor(public x: number) {}\n};'));
add('accepted-param-plain', PARAM, null, 'constructor parameters with types, markers and defaults, and no modifier', instance('class C {\n\tx: number;\n\tconstructor(x: number, y?: string, z: any = 1, ...rest: any[]) {\n\t\tthis.x = x;\n\t}\n}\nnew C(1);'));

const DECO = ['ts.invalid.decorator'];
/** @type {Array<[string, string, string]>} */
const DECOS = [
	['getter', 'class C {\n\t@d get x() {\n\t\treturn 1;\n\t}\n}', 'a getter'],
	['static-method', 'class C {\n\t@d static m() {}\n}', 'a static method'],
	['private-field', 'class C {\n\t@d #x = 1;\n}', 'a private field'],
	['constructor-parameter', 'class C {\n\tconstructor(@d x: number) {}\n}', 'a parameter of a constructor'],
	['class-expression', 'const C = @d class {};', 'a class expression'],
	['two', '@d @d class C {}', 'a class, twice'],
	['expression', '@(d(1)) class C {}', 'a class, with a parenthesized expression'],
	['declare-field', 'class C {\n\t@d declare x: number;\n}', 'a declare field, which would be removed'],
	['nested', 'function f() {\n\treturn class {\n\t\tm(a: number, @d b: string) {}\n\t};\n}', 'a parameter of a method of a class in a function']
];
for (const [k, s, d] of DECOS) add(`invalid-decorator-${k}`, DECO, TS, `a decorator on ${d}`, instance(`const d: any = () => () => {};\n${s}`));

const ACC = ['ts.invalid.accessor'];
/** @type {Array<[string, string, string]>} */
const ACCS = [
	['static', 'static accessor x = 1;', 'a static auto-accessor'],
	['private', 'accessor #x: number = 1;', 'an auto-accessor with a private name'],
	['no-value', 'accessor x?: number;', 'an auto-accessor without a value']
];
for (const [k, s, d] of ACCS) add(`invalid-accessor-${k}`, ACC, TS, d, instance(`class C {\n\t${s}\n}`));
add('accepted-accessor-name', ACC, null, 'a field, a method and a getter named accessor', instance('class C {\n\taccessor = 1;\n\tstatic accessor() {}\n}\nclass D {\n\tget accessor() {\n\t\treturn 1;\n\t}\n}'));

add(
	'accepted-ambient-class',
	[...ACC, ...DECO, 'ts.invalid.parameter-property', 'ts.erase.declarations'],
	null,
	'an accessor field, a decorator and a parameter property in a declare class, a decorator on it, and one in a declare function',
	moduleScript('const d: any = () => () => {};\ndeclare class A {\n\taccessor x: number;\n\t@d y: number;\n\tconstructor(public z: number);\n}\nexport declare class B {\n\tstatic accessor x: number;\n\t@d m(): void;\n}\n@d\ndeclare class C {}\nexport { d };')
);

const NS = ['ts.invalid.namespace'];
/** @type {Array<[string, string, string]>} */
const SPACES = [
	['function', 'namespace N {\n\texport type T = 1;\n\texport function f() {}\n}', 'a type and a function'],
	['class', 'namespace N {\n\tclass C {}\n}', 'a class that is not exported'],
	['nested', 'namespace N {\n\tnamespace M {\n\t\texport let x = 1;\n\t}\n}', 'a namespace with a variable'],
	['statement', 'namespace N {\n\tconsole.log(1);\n}', 'a statement'],
	['exported', 'export namespace N {\n\tinterface I {}\n\texport const x = 1;\n}', 'an interface and a constant, exported']
];
for (const [k, s, d] of SPACES) add(`invalid-namespace-${k}`, NS, TS, `a namespace that contains ${d}`, moduleScript(s));
add(
	'accepted-namespace',
	NS,
	null,
	'namespaces with type declarations, declare declarations and nested namespaces of types only, empty ones, and ambient ones',
	moduleScript(
		'namespace Empty {}\nnamespace N {\n\texport interface I {\n\t\ta: number;\n\t}\n\texport type T = I;\n\texport declare const x: number;\n\tdeclare function f(): void;\n\tdeclare class C {}\n\texport namespace M {\n\t\ttype U = T;\n\t\tnamespace Inner {}\n\t}\n}\nexport namespace Types {\n\texport type V = N.T;\n}\ndeclare namespace A {\n\tfunction f(): void;\n}\ndeclare module \'x\';\ndeclare module \'y\' {\n\texport interface W {}\n}\ndeclare global {\n\tinterface Window {\n\t\ty: number;\n\t}\n}'
	)
);

/** Positions of a template expression: key, the template around the expression, the place. @type {Array<[string, (x: string) => string, string]>} */
const POSITIONS = [
	['text', (x) => `{${x}}`, 'a text expression'],
	['if', (x) => `{#if n}a{:else if ${x}}b{/if}`, 'the test of an else if branch'],
	['each', (x) => `{#each [${x}] as y (y)}{n}{/each}`, 'the expression of an each block'],
	['each-key', (x) => `{#each [n] as y ([y, ${x}])}{n}{/each}`, 'the key of an each block'],
	['key', (x) => `{#key ${x}}{n}{/key}`, 'a key block'],
	['await', (x) => `{#await ${x} then y}{y}{/await}`, 'an await block'],
	['const', (x) => `{#if n}{@const y = ${x}}{y}{/if}`, 'a const tag'],
	['html', (x) => `{@html ${x}}`, 'an html tag'],
	['render', (x) => `{#snippet s(a: any)}{a}{/snippet}\n{@render s(${x})}`, 'an argument of a render tag'],
	['snippet-default', (x) => `{#snippet s(a: any = ${x})}{a}{/snippet}\n{@render s()}`, 'the default value of a snippet parameter'],
	['handler', (x) => `<button onclick={() => ${x}}>{n}</button>`, 'an event handler'],
	['spread', (x) => `<p {...[${x}]}>{n}</p>`, 'a spread attribute'],
	['use', (x) => `<p use:act={${x}}>{n}</p>`, 'the argument of an action'],
	['attach', (x) => `<p {@attach () => void ${x}}>{n}</p>`, 'an attachment'],
	['style', (x) => `<p style:color={${x}}>{n}</p>`, 'a style directive'],
	['class', (x) => `<p class:a={${x}}>{n}</p>`, 'a class directive'],
	['bind', (x) => `<input bind:value={() => n, () => ${x}} />`, 'the setter of a function binding'],
	['mixed', (x) => `<p title="a {${x}} b">{n}</p>`, 'an attribute with text']
];
/** The constructs of an expression, one for each position in turn. @type {Array<[string[], string]>} */
const CONSTRUCTS = [
	[ENUM, "(() => { enum E { A } return 'x'; })()"],
	[PARAM, 'class { constructor(private x: number) {} }'],
	[DECO, 'class { @act m() {} }'],
	[ACC, 'class { accessor x = 1; }']
];
POSITIONS.forEach(([k, at, d], i) => {
	const [spec, x] = CONSTRUCTS[i % CONSTRUCTS.length];
	const source = `${instance('let n: number = 1;\nfunction act(...xs: any[]): any {}')}\n`;
	add(`position-${k}`, spec, TS, `a construct that cannot be erased is an error in ${d}`, `${source}${at(x)}\n`);
});

const STATIC = ['ts.erase.static'];
const RUNES = { runes: true };
const NAMES =
	'type A = $foo;\ntype B<$P extends $$Bound = $> = { [K in keyof $P]: $P[K] } | typeof $$bar;\ninterface I extends $Base<typeof $x> {\n\ta: typeof arguments;\n\tm($p: $q): asserts $p is $r;\n\t[k: string]: $any;\n}\nlet x: typeof $count = 1;\nlet y!: typeof arguments;\nlet z: $$Foo.Bar | (($a: typeof $) => $b) | undefined;\nfunction f<$T extends typeof $count>(this: $This, a?: $a, ...r: $T[]): typeof $$zz {\n\treturn (a as $a) satisfies $b as any;\n}\nclass C<$U> extends Array<$V> implements $W<$$X> {\n\tp: typeof $count | undefined;\n}\nconst g = f<typeof $$bar>;\nnew C<typeof $count>();\n(f<typeof arguments>).call(undefined as any, <$c>1, x!, y);';
add('names-types', STATIC, null, 'names that start with $ and arguments in types of every kind are no references', instance(NAMES), RUNES);
add(
	'names-types-template',
	STATIC,
	null,
	'names that start with $ in the types of a template',
	`${instance('let items: number[] = [1];\nfunction f<T>(x: T): T {\n\treturn x;\n}')}\n{#snippet s(a: $a, b?: typeof $b)}{a}{b as $c}{/snippet}\n{#each items as item: $Item, i (item as $$Key)}\n\t{@const n: typeof $count = item}\n\t<p title={f<typeof $$foo>(n as any)}>{(n satisfies $d)!}{i}</p>\n{/each}\n{@render s(1 as typeof arguments)}\n`,
	RUNES
);
add('names-declared', STATIC, null, 'type-only and ambient declarations with names that start with $ declare nothing', instance("import type { $a } from './types.js';\nimport { type $b, type c as $c } from './types.js';\nimport type $d from './types.js';\ndeclare let $e: number;\ndeclare function $f(): void;\ndeclare class $g {}\ninterface $h {}\ntype $i = 1;\nlet x: number = 1;\ntype x2 = 1;\nconst x2 = x;"), RUNES);
add('names-mode', STATIC, null, 'rune names in types do not make a component a runes component', instance('export let a: number = 1;\nlet b: typeof $state | typeof $props | undefined;\nfunction f<T extends typeof $derived>() {}') + '\n{a}{b}\n');
add('names-value-arguments', STATIC, 'invalid_arguments_usage', 'arguments with a type around it is a reference', instance('let y: typeof arguments = arguments as typeof arguments;'), RUNES);
add('names-value-dollars', STATIC, 'global_reference_invalid', 'a name that starts with $$ in an instantiation expression is a reference', instance('const f = $$foo<typeof $$bar>;'), RUNES);
add('names-value-dollar', STATIC, 'global_reference_invalid', 'a dollar reference in a non-null assertion in the template is a reference', `${instance('let x: typeof $count = 1;')}\n<p>{$count!}{x}</p>\n`, RUNES);

/** Assignments to a constant: key, statement, whether the constant is assigned, description. @type {Array<[string, string, boolean, string]>} */
const TARGETS = [
	['nested', '(<any>(c as unknown)!) = 2;', true, 'three wrappers'],
	['compound', '(c satisfies number) += 2;', true, 'satisfies, with a compound assignment'],
	['update', 'c!++;', true, 'a non-null assertion, updated'],
	['array', '[(c as any), v] = [2, 3];', true, 'as, in an array pattern'],
	['object', '({ a: { b: c! } } = { a: { b: 2 } });', true, 'a non-null assertion, in a nested object pattern'],
	['arrow', 'const set = () => ((c as any) = 2);\nset();', true, 'as, in an arrow function'],
	['member', '(o as any).p = 2;\no!.p = 3;\n(<any>o.p)++;\n[(o.p as any)] = [1];', false, 'only members of constants'],
	['shadowed', 'function set(c: number) {\n\t(c as any) = 2;\n\t[c!] = [3];\n}\nset(1);', false, 'a parameter with the name of the constant'],
	['variable', '(v as any) = 1;\n(<any>v)++;\n[v!, { a: v as any }.a] = [1, 2];', false, 'variables and members']
];
for (const [k, s, bad, d] of TARGETS) add(`targets-${k}`, [...STATIC, 'scope.assign.const'], bad ? 'constant_assignment' : null, `an assignment target in wrappers is checked as its operand: ${d}`, instance(`const c: number = 1;\nconst o: any = { p: 1 };\nlet v: number = 1;\n${s}`), RUNES);
add('targets-import', [...STATIC, 'scope.assign.import'], 'constant_assignment', 'an import in a type assertion and a pattern is assigned', `${instance("import { x } from './x.js';")}\n<button onclick={() => ([(<any>x)] = [2])}>x</button>\n`, RUNES);
add('targets-snippet', [...STATIC, 'scope.assign.snippet-param'], 'snippet_parameter_assignment', 'a snippet parameter in an as expression is assigned', '<script lang="ts">\n\tlet n: number = 1;\n</script>\n\n{#snippet s(p: number)}\n\t<button onclick={() => ((p as any) = 2)}>{p}</button>\n{/snippet}\n{@render s(n)}\n', RUNES);

{
	const outs = model(statics.map((c) => staticInput(c.source, c.co)));
	statics.forEach((c, i) => {
		const out = outs[i];
		if (out.error) throw new Error(`${c.name}: ${out.error}`);
		if (!out.hypotheses.covered || !out.hypotheses.apart || !out.hypotheses.placed) throw new Error(`${c.name}: a hypothesis does not hold: ${JSON.stringify(out.hypotheses)}`);
		const errors = [...new Set(out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))];
		const warnings = out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'warning').map((/** @type {any} */ d) => d.code);
		if (errors.length > 1 || (errors[0] ?? null) !== c.want) throw new Error(`${c.name}: the model gives ${JSON.stringify(errors)}, not ${c.want}`);
		const options = Object.keys(c.co).length ? `\n\tcompileOptions: ${JSON.stringify(c.co)},` : '';
		const result = errors.length ? `kind: 'compile-error',${options}\n\terror: { code: ${JSON.stringify(errors[0])} }` : `kind: '${warnings.length ? 'compile-warning' : 'compile'}',${options}\n\twarnings: ${JSON.stringify(warnings)}`;
		emit(c.name, { 'main.svelte': c.source }, `${header(c.spec, c.description)}\n\t${result}`);
	});
}

// ---- store subscriptions ------------------------------------------------------------------------------
{
	const COUNT = "import { count } from './count.js';";
	const STORE = "import { subscribed } from './count.js';";
	const count_js = "export const subscribed = [];\nexport const count = {\n\tsubscribe(run) {\n\t\tsubscribed.push('count');\n\t\trun(5);\n\t\treturn () => {};\n\t}\n};\n";
	/** @type {Array<[string, string, string, string]>} */
	const cases = [
		['stores-type', 'let x: typeof $count = 1;\nfunction f<T extends typeof $count>(y: T): T {\n\treturn y;\n}', '{f<typeof $count>(x as typeof $count)}', 'a type query of a store name is no store subscription'],
		['stores-value', 'let x: typeof $count = 1;', '{x}{($count as typeof $count)!}', 'a dollar reference in wrappers is a store subscription']
	];
	const sources = cases.map(([, s, t]) => `${instance(`${COUNT}\n${STORE}\n${s}`)}\n<p>${t}</p>\n`);
	model(sources.map((s) => staticInput(s, {}))).forEach((out, i) => {
		const [name, , , d] = cases[i];
		if (out.error || out.diagnostics.length || !out.hypotheses.covered || !out.hypotheses.apart || !out.hypotheses.placed) throw new Error(`${name}: ${JSON.stringify(out.error ?? out.diagnostics)}`);
		// the component subscribes once to each store that the model finds; the text shows whether it did
		const subscribed = out.stores.map((/** @type {string} */ n) => n.slice(1));
		if (subscribed.length !== i) throw new Error(`${name}: the model gives the stores ${JSON.stringify(out.stores)}`);
		const child = sources[i].replace(`${STORE}\n\t`, '');
		const main = `<script>\n\timport Child from './Child.svelte';\n\timport { subscribed } from './count.js';\n\tsubscribed.length = 0;\n\texport function names() {\n\t\treturn subscribed;\n\t}\n</script>\n\n<Child />\n`;
		emit(
			name,
			{ 'main.svelte': main, 'Child.svelte': child, 'count.js': count_js },
			`${header(STATIC, d)}\n\tkind: 'runtime',\n\tmodes: ['client', 'hydrate'],\n\thtml: '<p>${i ? '15' : '1'}</p>',\n\n\ttest({ instance, assert }) {\n\t\tassert.deepEqual(instance.names(), ${JSON.stringify(subscribed)});\n\t}`
		);
	});
}

// ---- the programs that run ----------------------------------------------------------------------------

/** mulberry32 @param {number} seed */
function rng(seed) {
	let a = seed >>> 0;
	return () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** Random expressions with TypeScript wrappers at every depth. @param {number} seed */
function expressions(seed) {
	const rand = rng(seed);
	const pick = (/** @type {number} */ k) => Math.floor(rand() * k);
	const one = (/** @type {string[]} */ xs) => xs[pick(xs.length)];
	/** @param {string} e */
	const wrap = (e) => {
		const w = [`(${e} as any)`, `(${e} satisfies unknown)`, `(${e})!`, `(<any>${e})`, `(${e} as unknown as any)`, `id<any>(${e})`, `(id<any>)(${e})`, `(${e})!!`, e, e];
		return one(w);
	};
	/** @param {number} n @returns {string} */
	const num = (n) => wrap(n === 0 ? one(['a', 'b', '7', 'o.p', 'o!.p', '(o as any).p']) : one([`(${num(n - 1)} + ${num(n - 1)})`, `(${num(n - 1)} * ${num(n - 1)})`, `(${num(n - 1)} - ${num(n - 1)})`, `(${bool(n - 1)} ? ${num(n - 1)} : ${num(n - 1)})`, `add(${num(n - 1)}, ${num(n - 1)})`, `next()`]));
	/** @param {number} n @returns {string} */
	const str = (n) => wrap(n === 0 ? one(['s', "'z'", 'o.q', "o['q']", "(o as any)['q' as string]"]) : one([`(${str(n - 1)} + ${num(n - 1)})`, `(typeof ${num(n - 1)})`, `(${bool(n - 1)} ? ${str(n - 1)} : ${str(n - 1)})`]));
	/** @param {number} n @returns {string} */
	const bool = (n) => wrap(n === 0 ? one(['true', 'false', "('p' in o)"]) : one([`(${num(n - 1)} < ${num(n - 1)})`, `!${bool(n - 1)}`, `(${bool(n - 1)} && ${bool(n - 1)})`, `(${num(n - 1)} === ${num(n - 1)})`, `(${bool(n - 1)} || ${bool(n - 1)})`]));
	return Array.from({ length: 12 }, (_, i) => [num, str, bool][i % 3](3));
}

const LOG = "import { log } from './log.js';";
const log_js = "export function log(...xs) {\n\tconsole.log(xs.map(String).join(','));\n}\n";
const EXPR = ['ts.erase.expressions'];
const ANN = ['ts.erase.annotations'];
const DECL = ['ts.erase.declarations'];
/** The programs: name, requirements, description, instance script, template expressions. @type {Array<[string, string[], string, string, string[]]>} */
const programs = [
	...[1, 2, 3].map((seed) => /** @type {[string, string[], string, string, string[]]} */ ([
		`run-expressions-${seed}`,
		EXPR,
		'random expressions with as, satisfies, !, <T> and instantiation expressions at every depth have the values of their operands',
		'let a: number = 3;\nlet b: number = 4;\nlet s: string = \'x\';\nlet calls: number = 0;\nconst o: any = { p: 2, q: \'y\' };\nfunction id<T>(x: T): T {\n\treturn x;\n}\nfunction add(x: number, y: number): number {\n\treturn x + y;\n}\nfunction next(): number {\n\tcalls++;\n\treturn calls;\n}\n' + expressions(seed).map((e) => `log(${e});`).join('\n') + '\nlog(calls);',
		expressions(seed + 100).filter((e) => !e.includes('next()')).slice(0, 4)
	])),
	[
		'run-effects',
		EXPR,
		'the operand of a wrapper is evaluated once, in order, and a wrapped target is assigned',
		"let n: number = 0;\nconst o: any = { p: 1 };\nfunction step(name: string): number {\n\tlog(name, n);\n\tn = n + 1;\n\treturn n;\n}\nlog((step('a') as any) + step('b')!, <number>step('c'));\n(n as any) = 10;\n(<any>n) += (step('d') satisfies number);\nn!++;\n(o.p as any) = n!;\n(o! as any).p += 5;\nlog(n, o.p);\nfalse as boolean && (step('e') as any);\n((true as any) || step('f'))!;\nlog(typeof (step<any>), n);",
		['n!', '(o as any).p as number', '(n as any) > (3 as number)']
	],
	[
		'run-functions',
		ANN,
		'a this parameter, optional markers, defaults, type parameters, predicates and assertion signatures',
		"function f(this: any, a: number, b?: string, c: number = a as number): string {\n\treturn typeof this + a + b + c;\n}\nfunction is<T extends unknown>(x: T | null): x is T {\n\treturn x !== null;\n}\nfunction check(x: unknown): asserts x is number {\n\tif (typeof x !== 'number') log('no number');\n}\nfunction only(this: { k: number }) {\n\treturn this.k;\n}\nconst o: { k: number; only: typeof only; f: typeof f } = { k: 7, only, f };\nlog(f(1), f(2, 'x'), f(3, 'y', 4));\nlog(is<number>(1), is(null), o.only(), o.f(5));\ncheck('s');\ncheck(1);\nlet late!: number;\nlog(late);\nlate = 2;",
		['late', 'o.only()', 'is<any>(late as any)']
	],
	[
		'run-fields',
		[...ANN, ...DECL],
		'fields with public, private, protected, readonly and override are defined; declare fields are not, also when a superclass has them',
		"abstract class A<T> {\n\tpublic a: number = 1;\n\tprivate b = 'b';\n\tprotected c?: T;\n\treadonly d!: string;\n\tdeclare e: number;\n\tshared: number = 1;\n\tkept: number = 2;\n}\ninterface Shape {}\nclass B extends A<number> implements Shape, Iterable<number> {\n\toverride shared: number = 3;\n\tdeclare kept: number;\n\tprotected declare readonly f: string;\n\tpublic override readonly a = 5;\n\tstatic s: number = 1;\n}\nabstract class C extends B {\n\tabstract m(): void;\n\tprotected abstract n?(): void;\n\tg: any;\n}\nconst b: any = new B();\nconst c: any = new (C as any)();\nlog(Object.keys(b));\nlog(Object.keys(c));\nlog('c' in b, 'd' in b, 'e' in b, 'f' in b, b.a, b.shared, b.kept, b.c);",
		['Object.keys(new B() as any)', "('e' in b) as boolean", '(b as B).kept!']
	],
	[
		'run-members',
		[...ANN, ...DECL],
		'modifiers of methods, accessors, constructors, static members and private fields, optional methods, class expressions with implements; abstract methods are removed',
		"interface Shape {}\nabstract class A<T> {\n\tprotected constructor() {}\n\tpublic m<U>(this: A<T>, x: U): U {\n\t\treturn x;\n\t}\n\tprivate get p(): number {\n\t\treturn 1;\n\t}\n\tprotected set p(v: number) {}\n\tprivate static async n?(): Promise<void> {}\n\topt?(): void {}\n\tabstract gone(): void;\n\tprivate static readonly s: number = 1;\n\tstatic declare t: number;\n\treadonly #q?: number = 2;\n\treadonly 'k' = 3;\n\tz: T | undefined;\n}\nclass B extends (A<number>) implements Shape {\n\toverride m(x: any): any {\n\t\treturn x;\n\t}\n\tprotected override readonly z = 4;\n\tdeclare private readonly y: string;\n}\nconst b: any = new B();\nlog(Object.keys(b));\nlog('y' in b, b.z);",
		["Object.keys(new (B as any)())", "('z' in b) as boolean"]
	],
	[
		'run-declarations',
		DECL,
		'interfaces, type aliases, declare declarations, namespaces of types and overload signatures of functions do nothing',
		"interface I {\n\ta: number;\n}\ntype T = I | string;\ndeclare const ambient: number;\ndeclare let other: string, third: I;\ndeclare function gone(x: number): void;\ndeclare class Gone {\n\tx: number;\n\tm(): void;\n}\ndeclare module 'nowhere' {\n\tinterface J {}\n}\ndeclare global {\n\tinterface Window {\n\t\tx: number;\n\t}\n}\nnamespace Types {\n\texport type U = T;\n\texport declare const v: number;\n\tnamespace Inner {}\n}\nfunction over(x: string): string;\nfunction over(x: number, y: number): number;\nfunction over(x: any, y?: any): any {\n\treturn y ? x + y : x;\n}\nlog(over('a'), over(1, 2));\nlog(typeof over);",
		['over(3, 4)', "over('z') as string"]
	]
];
{
	const sources = programs.map(([, , , script, xs]) => `${instance(`${LOG}\n${script}`)}\n<p>${xs.map((x) => `{${x}}`).join('|')}</p>\n`);
	const inputs = sources.map((source) => {
		const ast = parse(source, { modern: true });
		const { conv } = converter(cpMap(source), true);
		const p = /** @type {any} */ (ast.fragment.nodes.find((n) => n.type === 'RegularElement'));
		return { prog: /** @type {any} */ (ast.instance).content.body.map(conv), xs: p.fragment.nodes.filter((/** @type {any} */ n) => n.type === 'ExpressionTag').map((/** @type {any} */ n) => conv(n.expression)) };
	});
	model(inputs).forEach((out, i) => {
		const [name, spec, d, , xs] = programs[i];
		if (out.error) throw new Error(`${name}: ${out.error}`);
		if (out.values.length !== xs.length || out.values.includes('undefined')) throw new Error(`${name}: values ${JSON.stringify(out.values)}`);
		const test = (/** @type {string} */ f) => `\n\n\t${f}({ assert, logs }) {\n\t\tassert.deepEqual(logs, lines);\n\t}`;
		const body = `${header(spec, d)}\n\tkind: 'runtime',\n\tcompileOptions: {"runes":true},\n\thtml: ${JSON.stringify(`<p>${out.values.join('|')}</p>`)},${test('test')},${test('testServer')}`;
		emit(name, { 'main.svelte': sources[i], 'log.js': log_js }, body);
		const file = `${name}/test.js`;
		files.set(file, /** @type {string} */ (files.get(file)).replace('\nexport default', `\n/** The lines that \`svelte-model typescript\` gives for the erased program. */\nconst lines = ${JSON.stringify(out.out)};\n\nexport default`));
	});
}

// ---- the modules that are loaded ----------------------------------------------------------------------
{
	const LOADED = "import { loaded } from './loaded.js';";
	const RENDER = '<p>{loaded.join(\',\')}</p>\n';
	/** name, module script, instance script, description. @type {Array<[string, string, string, string]>} */
	const cases = [
		[
			'modules-imports',
			"import type { A } from './a.js';\nimport { type B } from './b.js';",
			"import type C from './c.js';\nimport type * as D from './d.js';\nimport { type E } from './e.js';\nimport { type F, type F2 as G } from './f.js';\nimport { type H, h as i } from './h.js';\nimport j, { type J } from './j.js';\nimport { type N, n } from './n.js';\nimport './k.js';\nimport {} from './l.js';\nimport * as m from './m.js';\nlet x: A | B | C | D.X | E | F | G | H | J | N = [i, j, m.x, n];",
			'imports in both scripts: type-only declarations, specifiers marked type alone and beside others, a default import, a namespace import, no specifiers'
		],
		[
			'modules-exports',
			"export type { A } from './a.js';\nexport type * from './b.js';\nexport type * as C from './c.js';\nexport { type D, type D2 as E } from './d.js';\nexport { type F, x as f } from './f.js';\nexport * from './g.js';\nexport * as h from './h.js';\nexport { x as i } from './i.js';\ntype J = 1;\nexport type { J };\nexport { type J as K };",
			'',
			'exports of the module script: type-only declarations, specifiers marked type alone and beside others, and export *'
		]
	];
	const sources = cases.map(([, m, s]) => `${moduleScript(m)}\n${instance(s ? `${LOADED}\n${s}` : LOADED)}\n${RENDER}`);
	const inputs = sources.map((source) => {
		const ast = /** @type {any} */ (parse(source, { modern: true }));
		const { conv } = converter(cpMap(source), false);
		return { modules: [...ast.module.content.body, ...ast.instance.content.body].map(conv) };
	});
	model(inputs).forEach((out, i) => {
		const [name, m, s, d] = cases[i];
		if (out.error || !out.statements) throw new Error(`${name}: ${out.error}`);
		const letters = [...new Set([...`${m}\n${s}`.matchAll(/'\.\/(\w)\.js'/g)].map((x) => x[1]))];
		const own = Object.fromEntries(letters.map((l) => [`${l}.js`, `${LOADED}\nloaded.push('${l}');\nexport const ${l === 'g' ? 'y' : 'x'} = '${l}';\n${{ n: `export const n = '${l}';\n`, h: `export const h = '${l}';\n`, j: `export default '${l}';\n` }[l] ?? ''}`]));
		// the order of evaluation of the modules is that of the requests (ECMA-262 InnerModuleEvaluation)
		const loaded = out.requests.filter((/** @type {string} */ r) => r !== './loaded.js').map((/** @type {string} */ r) => r.slice(2, -3));
		emit(name, { 'main.svelte': sources[i], 'loaded.js': 'export const loaded = [];\n', ...own }, `${header(['ts.erase.imports'], d)}\n\tkind: 'runtime',\n\thtml: ${JSON.stringify(`<p>${loaded.join(',')}</p>`)}`);
	});
}

// ---- files --------------------------------------------------------------------------------------------

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : []);

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length > 0) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${count} tests to ${path.relative(ROOT, OUT)}`);
}
