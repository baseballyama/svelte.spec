#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-04-state-04) for the static errors of state
 * fields (sec-state-field-declarations, sec-state-fields-early-errors) and of duplicate class members
 * (sec-state-fields-duplicate-members) from the Lean model: `svelte-model pkg-04-state-04`
 * (formal/lean/SvelteStatic/Pkg04State04*.lean), the definition that the theorems of the package are
 * about:
 *
 * - forms-*: every form of a state field declaration (state.field.forms), in the constructor after
 *   `super()` and other statements (state.field.constructor-position);
 * - placement-*: the invalid places of the rune call (state.field.invalid-static, -computed, -nested,
 *   -operator);
 * - duplicate-*: state fields declared twice (state.field.duplicate);
 * - assign-*: assignments before the declaration in the constructor (state.field.invalid-assignment,
 *   state.field.assignment-in-nested-function);
 * - field-*: computed class fields (state.field.invalid-assignment-field, -after, -identifier-key);
 * - member-*: duplicate class members (state.field.duplicate-member, -plain, -order, -static-fields,
 *   -accessor-pair, state.field.predeclared, state.field.static-same-name);
 * - component-*: classes in components, in both modes and with TypeScript (ts.erase.static);
 * - own-*: the own properties of an instance on the client (state.field.predeclared).
 *
 * An error needs a test of its own; the classes that are accepted are combined, with a comment for
 * each class. The syntax trees are those of `svelte/compiler` `parse`: only the parser is taken from
 * the reference, and the results are those of the model.
 *
 * Not generated, because of defects of the reference:
 * - `[x] = 1` with an identifier `x`, and a static field, before the state field `x` (rejected,
 *   sec-annex-f-state-fields; tests 04-state/field-computed-identifier-key-ok and
 *   04-state/field-static-same-name);
 * - an assignment to `this.n` in a computed key of a class nested in the constructor (accepted), and
 *   one in a field initializer of a class that is itself nested in a constructor (rejected). Both are
 *   reported by the package.
 *
 *   node tools/lean-packages/04-state-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { cpMap, esConverter } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-04-state-04');
const check = process.argv.includes('--check');

/** Runs a command of the model on an array of inputs. @param {string} cmd @param {any} input */
const model = (cmd, input) => JSON.parse(execFileSync(MODEL, [cmd], { input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString());

// ---- the syntax trees (as tools/lean-packages/05-derived-effects-01.js) --------------------------

/** The nodes that the model keeps as `node`s and `esConverter` removes. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** Whether a class element is erased with the types (ts.erase.declarations): a field with `declare`,
 *  an abstract member, an overload signature and an index signature. @param {any} m */
const erased = (m) => m.declare || m.abstract || m.type === 'TSIndexSignature' || m.value?.type === 'TSDeclareMethod';

/** A computed key without its TypeScript wrappers (ts.erase.expressions): the model gets the name of a
 *  key next to its expression. @param {any} k @returns {any} */
const bare = (k) => (/^TS.*(Expression|Assertion)$/.test(k.type) ? bare(k.expression) : k);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. The class elements that TypeScript erases, and the wrappers around computed
 *  keys, are left out: the erasure of the model (`Prog.erase`) removes only the wrappers around
 *  expressions. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	if (n.type === 'ClassBody') n = { ...n, body: n.body.filter((/** @type {any} */ m) => !erased(m)) };
	if (n.computed && n.key) n = { ...n, key: bare(n.key) };
	if (n.computed && n.property) n = { ...n, property: bare(n.property) };
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The syntax trees of the statements of the scripts and of every JavaScript fragment of the
 *  template of a component. @param {string} source */
function treesOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const { conv } = esConverter(cpMap(source));
	/** @type {any[]} */
	const trees = [];
	const js = (/** @type {any} */ n) => trees.push(unmark(conv(mark(n))));
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return trees;
}

/** The input of the model for a file. @param {string} file @param {string} source */
function inputOf(file, source) {
	if (file.endsWith('.svelte')) return { component: convert(source).component, trees: treesOf(source) };
	return { roots: treesOf(`<script module>${source}</script>`) };
}

// ---- the cases ---------------------------------------------------------------------------------

const R = (/** @type {string} */ s) => `state.field.${s}`;

/** @type {Array<{ name: string, spec: string[], description: string, file: string, source: string, runtime?: 'own' | 'forms' }>} */
const cases = [];
const add = (/** @type {string} */ name, /** @type {string} */ spec, /** @type {string} */ description, /** @type {string} */ source, file = 'main.svelte.js') =>
	cases.push({ name, spec: spec.split(' ').map(R), description, file, source: source.endsWith('\n') ? source : source + '\n' });

const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');
const cls = (/** @type {string} */ body, head = 'class C') => `${head} {\n${indent(body)}\n}`;
const ctor = (/** @type {string} */ body, params = '') => `constructor(${params}) {\n${indent(body)}\n}`;
/** A Svelte module with one class. @param {string} name @param {string} spec @param {string} d @param {string} body */
const one = (name, spec, d, body) => add(name, spec, d, `${cls(body, 'export class C')}`);
/** A Svelte module with several accepted classes, each with a comment. @param {string} name @param {string} spec @param {string} d @param {Array<[string, string]>} bodies */
const many = (name, spec, d, bodies) =>
	add(name, spec, d, bodies.map(([c, body], i) => `// ${c}\n${cls(body, `export class C${i}`)}`).join('\n\n'));

// ---- the forms and the placement ---------------------------------------------------------------

add('forms-body', 'forms', 'state fields of a class body with an identifier, a private name, a string and a numeric literal as key', ['$state', '$state.raw'].map((r, i) => cls(`x = ${r}(1);\n#x = ${r}(1);\n'aria-pressed' = ${r}({});\n0 = ${r}();\nget y() {\n\treturn this.#x;\n}`, `export class C${i}`)).join('\n\n'));
add(
	'forms-constructor',
	'forms constructor-position',
	'state fields declared in a constructor after super(), declarations, blocks and other declarations',
	`class A {}\n\n${['$state', '$state.raw'].map((r, i) => cls(`#x;\n${ctor(`super();\nconst y = 1;\nif (y) {\n\tconsole.log(y);\n}\nthis.x = ${r}(y);\nthis.#x = ${r}(y);\nfor (const z of [y]) console.log(z);\nthis['aria-pressed'] = ${r}({});\nthis[0] = ${r}();`)}\nget z() {\n\treturn this.#x;\n}`, `export class C${i} extends A`)).join('\n\n')}`
);

one('placement-static', 'invalid-static', '$state as the value of a static class field', 'static x = $state(0);');
one('placement-static-private', 'invalid-static', '$state.raw as the value of a static private class field', 'static #x = $state.raw(0);\nstatic get y() {\n\treturn C.#x;\n}');
one('placement-computed', 'invalid-computed', '$state as the value of a class field with a computed string literal key', "['x'] = $state(0);");
add('placement-computed-member', 'invalid-computed', '$state.raw assigned to a computed member of this whose key is a variable', `const key = 'x';\n\n${cls(ctor('this[key] = $state.raw(0);'), 'export class C')}`);
one('placement-block', 'invalid-nested', '$state assigned to this.x in a block of a constructor', ctor('{\n\tthis.x = $state(0);\n}'));
one('placement-nested-function', 'invalid-nested', '$state.raw assigned to this.x in an arrow function in a constructor', ctor('const f = () => {\n\tthis.x = $state.raw(0);\n};\nf();'));
one('placement-method', 'invalid-nested', '$state assigned to this.x in a method that follows the constructor', `${ctor('')}\nm() {\n\tthis.x = $state(0);\n}`);
one('placement-setter', 'invalid-nested', '$state assigned to this.x in a setter', 'set y(v) {\n\tthis.x = $state(v);\n}');
one('placement-compound', 'invalid-operator', '$state as the right operand of a compound assignment', ctor('this.x += $state(0);'));
one('placement-object', 'invalid-operator', '$state.raw assigned to a member of a member of this', ctor('this.a = {};\nthis.a.x = $state.raw(0);'));
one('placement-chained', 'invalid-operator', '$state as the right operand of an assignment that is the right operand of another one', ctor('this.y = this.x = $state(0);'));

// ---- state_field_duplicate ---------------------------------------------------------------------

one('duplicate-body', 'duplicate', 'two state fields of the class body, with an identifier and a string literal as key', "x = $state(0);\ny = 1;\n'x' = $state.raw(1);");
one('duplicate-numeric', 'duplicate', 'two state fields of the class body whose numeric keys are the same String', '16 = $state(0);\n0x10 = $derived(1);');
one('duplicate-constructor', 'duplicate', 'two state fields of the constructor, the first after an assignment to the field', ctor("this.x = 1;\nthis.x = $state(0);\nthis['x'] = $state(1);"));
one('duplicate-both', 'duplicate', 'a private state field of the class body and of the constructor', `#x = $state(0);\n${ctor('this.#x = $state(1);')}\nget y() {\n\treturn this.#x;\n}`);
add('duplicate-shadowed', 'duplicate duplicate-member-plain', 'two class fields whose values call a parameter named $state are not state fields', `export function f($state) {\n${indent(`return ${cls('x = $state(0);\nx = $state(1);', 'class')};`)}\n}`);
add('duplicate-shadowed-constructor', 'duplicate invalid-assignment', 'assignments of calls of a parameter named $state are not state field declarations', `export function f($state) {\n${indent(`return ${cls(ctor('this.x = 1;\nthis.x = $state(0);\nthis.x = $state(1);'), 'class')};`)}\n}`);

// ---- state_field_invalid_assignment ------------------------------------------------------------

one('assign-block', 'invalid-assignment', 'an assignment in a nested block before the declaration', ctor('if (true) {\n\tfor (;;) {\n\t\tthis.x = 1;\n\t\tbreak;\n\t}\n}\nthis.x = $state(0);'));
one('assign-update-literal', 'invalid-assignment', "an update of this['x'] before the declaration of this.x", ctor("this['x']++;\nthis.x = $state(0);"));
one('assign-private-compound', 'invalid-assignment', 'a compound assignment to a private field before the declaration', `#x;\n${ctor('this.#x ??= 1;\nthis.#x = $state.raw(0);')}\nget y() {\n\treturn this.#x;\n}`);
one('assign-operand', 'invalid-assignment', 'an assignment that is an operand of another expression before the declaration of a derived field', ctor('const y = [1, (this.x = 1)];\nthis.x = $derived(y);'));
one('assign-parameter', 'invalid-assignment', 'an assignment in a default value of a parameter of the constructor', ctor('this.x = $state(y);', 'y = (this.x = 1)'));
one('assign-heritage', 'invalid-assignment', 'an assignment in the superclass expression of a nested class', ctor('class B extends (this.x = 1, Object) {}\nthis.x = $state(B);'));
many('assign-nested-functions', 'assignment-in-nested-function', 'assignments inside functions nested in the constructor before the declaration', [
	['functions', ctor('const f = () => (this.x = 1);\nconst g = () => {\n\tthis.x++;\n};\nfunction h() {\n\tthis.x = 1;\n}\nthis.x = $state([f, g, h]);')],
	['methods of an object and of a class', ctor("const o = {\n\tm() {\n\t\tthis.x = 1;\n\t},\n\tset y(v) {\n\t\tthis['x'] = v;\n\t}\n};\nclass B {\n\tm() {\n\t\tthis.x = 1;\n\t}\n}\nthis.x = $state([o, B]);")]
]);
many('assign-accepted', 'invalid-assignment', 'what does not assign the state field before its declaration', [
	['reads and deletes the field', ctor("console.log(this.x, this['x'], 'x' in this);\ndelete this.x;\nthis.x = $state(0);")],
	['assigns a property of the field', ctor('this.x?.y;\nthis.x.y = 1;\nthis.x.y++;\nthis.x = $state(0);')],
	['assigns members with other names, or whose name is not known', ctor("const x = 'x';\nthis.y = 1;\nthis[x] = 1;\nthis[`x`] = 1;\nx.x = 1;\nthis.x = $state(0);")],
	['assigns the public field before the declaration of the private one', `#x;\n${ctor('this.x = 1;\nthis.#x = $state(0);')}\nget y() {\n\treturn this.#x;\n}`],
	['assigns the field after its declaration, and in it', ctor('this.x = $state((this.x = 1));\nthis.x = 2;\nthis.x++;')],
	['assigns a field of the class body', `${ctor('this.x = 1;')}\nx = $state(0);`],
	['an initializer and a static block have another this', ctor('class B {\n\ty = (this.x = 1);\n\tstatic {\n\t\tthis.x = 1;\n\t}\n}\nthis.x = $state(B);')],
	['assigns the field in an initializer of the class', `y = (this.x = 1);\n${ctor('this.x = $state(0);')}`]
]);

one('field-before', 'invalid-assignment-field', 'a computed string literal field with an initializer before the state field', "['x'] = 1;\ny = 1;\nx = $state(0);");
one('field-before-constructor', 'invalid-assignment-field', 'a computed numeric literal field with an initializer before a state field of the constructor', `[1] = 1;\n${ctor("this['1'] = $state(0);")}`);
many('field-after', 'invalid-assignment-field-after', 'computed literal fields after the state field', [
	['after a state field of the class body', "x = $state(0);\n['x'] = 1;"],
	['after the constructor', `${ctor('this.x = $state(0);')}\n['x'] = 1;`]
]);
many('field-no-initializer', 'invalid-assignment-field', 'computed fields without an initializer, or with another name, before the state field', [
	['before a state field of the class body', "['x'];\n['y'] = 1;\nx = $state(0);"],
	['before the constructor', `['x'];\n#x;\n${ctor('this.x = $state(0);\nthis.#x = $state(0);')}\nget z() {\n\treturn this.#x;\n}`]
]);
many('distinct-names', 'duplicate-member-distinct-names', 'members with the keys #x and \'#x\', and a static method x with an instance member \'@x\'', [
	['a private state field and a public one', "#x = $state(0);\n'#x' = $state(1);\nget y() {\n\treturn this.#x;\n}"],
	['a private field and a public one', "#x = 1;\n'#x' = 2;\nget y() {\n\treturn this.#x;\n}"],
	['a computed field before the private state field of the constructor', `['#x'] = 1;\n#x;\n${ctor('this.#x = $state(0);')}\nget y() {\n\treturn this.#x;\n}`],
	['a static method and an instance method', "static x() {}\n'@x'() {}"]
]);
add('field-identifier-key', 'invalid-assignment-field-identifier-key', 'computed fields whose keys are not literals', `const x = 'y';\nconst o = { x };\n\n// before the state field\n${cls("[`x`] = 1;\n[o.x] = 1;\n[(0, 'x')] = 1;\nx = $state(0);", 'export class C0')}\n\n// an identifier after the state field\n${cls('x = $state(0);\n[x] = 1;', 'export class C1')}`);

// ---- duplicate_class_field ---------------------------------------------------------------------

const X = { method: 'x() {}', getter: 'get x() {\n\treturn 1;\n}', setter: 'set x(v) {}', field: 'x;', init: 'x = 1;' };
const IN_CTOR = ctor('this.x = $state(0);');
const SEP = 'y = 1;\n#x = 2;\nz() {\n\treturn this.#x;\n}';
one('member-state-method', 'duplicate-member', 'a method after a state field with the same name', `x = $state(0);\n${SEP}\n${X.method}`);
one('member-getter-state', 'duplicate-member', 'a getter before a state field with the same name', `${X.getter}\nx = $state(0);`);
one('member-state-initialized', 'duplicate-member', 'a class field with an initializer after a state field with the same name', "x = $state.raw(0);\n'x' = 1;");
one('member-constructor-initialized', 'duplicate-member', 'a class field with an initializer, and a state field of the constructor with the same name', `${X.init}\n${IN_CTOR}`);
one('member-constructor-method', 'duplicate-member', 'a method after the constructor that declares a state field with the same name', `${ctor('this.x = $derived(0);')}\n${X.method}`);
one('member-constructor-accessors', 'duplicate-member', 'a getter and a setter with the name of a state field of the constructor', `${X.getter}\n${X.setter}\n${IN_CTOR}`);

/** @type {Array<[string, string, string]>} */
const PLAIN = [
	['fields', 'two class fields without an initializer', `x;\n${SEP}\n'x';`],
	['private-fields-literal', 'an initialized field and one without an initializer', 'x = 1;\nx;'],
	['methods', 'two methods, one with a string literal key', `${X.method}\n${SEP}\n'x'() {}`],
	['static-methods', 'two static methods', `static ${X.method}\nstatic ${X.method}`],
	['getters', 'two getters', `${X.getter}\n${X.setter}\n${X.getter}`],
	['setters', 'two static setters', `static ${X.setter}\nstatic ${X.setter}`],
	['field-method', 'a field and a method', `${X.field}\n${X.method}`],
	['getter-field', 'a getter and a field', `${X.getter}\n${X.init}`],
	['method-getter', 'a method and a getter', `${X.method}\n${X.getter}`],
	['method-setter', 'a getter, a method and a setter', `${X.getter}\n${X.method}\n${X.setter}`]
];
for (const [k, d, body] of PLAIN) one(`member-plain-${k}`, 'duplicate-member-plain', `${d} with the same name`, body);

many('member-order', 'duplicate-member-order', 'a method after a getter or a setter with the same name', [
	['after a getter', `${X.getter}\n${X.method}`],
	['after a setter', `${X.setter}\n${X.method}`],
	['after both, static', `static ${X.getter}\nstatic ${X.setter}\nstatic ${X.method}`]
]);
many('member-static-fields', 'duplicate-member-static-fields', 'static class fields with the names of other members', [
	['static fields', "static x = 1;\nstatic x = 2;\nstatic 'x';"],
	['static fields and other members', `static ${X.init}\n${X.init}\nstatic ${X.method}\nstatic ${X.init}`]
]);
many('member-accessor-pair', 'duplicate-member-accessor-pair', 'accessor pairs, static and instance members, and computed members with the same name', [
	['a getter and a setter', `${X.getter}\n${X.setter}`],
	['a setter and a getter', `${X.setter}\n${X.getter}`],
	['static and instance methods', `static ${X.method}\n${X.method}\nstatic y() {}\ny = $state(0);`],
	['static and instance accessors', `${X.getter}\nstatic ${X.getter}\n${X.setter}\nstatic ${X.setter}`],
	['computed members and a static method named constructor', "x() {}\n['x']() {}\n['x'] = 1;\nstatic constructor() {}\nconstructor() {}"]
]);
many('member-static-same-name', 'static-same-name', 'a static class field after a state field with the same name', [
	['after a state field of the class body', "x = $state(0);\nstatic x = 1;"],
	['after the constructor', `${IN_CTOR}\nstatic ${X.init}`]
]);
many('member-predeclared', 'predeclared', 'class fields without an initializer and with the name of a state field of the constructor', [
	['before the constructor', `x;\n#x;\n${ctor('this.x = $state(0);\nthis.#x = $state(0);')}\nget y() {\n\treturn this.#x;\n}`],
	['after the constructor, with a literal key', `${ctor("this.x = $state(0);\nthis[0] = $derived(1);")}\n'x';\n0;`]
]);
one('member-predeclared-twice', 'predeclared duplicate-member-plain', 'two class fields without an initializer and with the name of a state field of the constructor', `x;\n${IN_CTOR}\nx;`);

// ---- components --------------------------------------------------------------------------------

const DUP = cls(`${X.method}\n${X.method}`);
const script = (/** @type {string} */ s, attrs = '') => `<script${attrs}>\n${indent(s)}\n</script>`;
add('component-legacy', 'duplicate-member-plain', 'duplicate members in a component without runes, which is in legacy mode', script(`${DUP}\nnew C();`), 'main.svelte');
add('component-runes', 'duplicate-member-plain', 'duplicate members in a component that a rune reference in its template puts in runes mode', `${script(`${DUP}\nnew C();`)}\n\n<button onclick={() => {\n\tlet x = $state(0);\n\tconsole.log(x);\n}}>x</button>`, 'main.svelte');
add('component-module-script', 'invalid-assignment', 'an assignment before the declaration in a class of the module script', script(cls(ctor('this.x = 1;\nthis.x = $state(0);')), ' module'), 'main.svelte');
add('component-template', 'duplicate-member', 'a state field and a method with the same name in a class expression of the template', `<p>{typeof class {\n\tx = $state(0);\n\tx() {}\n}}</p>`, 'main.svelte');
add('component-ts', 'duplicate predeclared', 'TypeScript wrappers around the rune calls and the target', script(cls(`x: number;\n${ctor('(this as any).y = 1;\nthis.x = $state(0)!;\nthis.x = $state(1) as number;')}`), ' lang="ts"'), 'main.svelte');
add(
	'component-ts-members',
	'duplicate-member duplicate-member-plain',
	'class elements that TypeScript erases do not conflict with members of the same name',
	script([['class C0', 'declare x: number;\nx = $state(0);'], ['class C1', 'x() {}\ndeclare x: number;'], ['abstract class C2', 'abstract x(): void;\nx = $state(0);'], ['abstract class C3', `abstract get x(): number;\n${ctor('this.x = $state(0);')}`]].map(([h, b]) => cls(b, h)).join('\n\n'), ' lang="ts"'),
	'main.svelte'
);
add('component-ts-key', 'invalid-assignment-field', 'a TypeScript wrapper around the literal key of a computed field before the state field', script(cls("['x' as const] = 1;\nx = $state(0);"), ' lang="ts"'), 'main.svelte');
add('component-ts-assigned-key', 'invalid-assignment', 'TypeScript wrappers around this and around the literal key of an assignment before the declaration', script(cls(ctor("(this as any)['x' as const] = 1;\nthis.x = $state(0);")), ' lang="ts"'), 'main.svelte');

// ---- own properties on the client --------------------------------------------------------------

/** @type {Array<[string, string]>} */
const OWN = [
	['Predeclared', `a = 1;\ncount;\nb;\n${ctor('this.c = 1;\nthis.count = $state(0);\nthis.count = 1;')}`],
	['Literal', `${ctor('this.count = $state(1);\nthis.a = 1;')}\n'count';`],
	['Plain', `a;\n${ctor('this.count = $state(1);\nthis.b = 1;')}`],
	['Body', `static s = 1;\ncount = $state(1);\n#d = 1;\nget d() {\n\treturn this.#d;\n}\na = 1;`]
];
cases.push({
	name: 'own-properties',
	spec: [R('predeclared')],
	description: 'the own properties of instances: a predeclared field creates none, and the state field is read and is reactive',
	file: 'main.svelte',
	runtime: 'own',
	source: `${script(`${OWN.map(([n, b]) => cls(b, `class ${n}`)).join('\n\n')}\n\nconst objects = [${OWN.map(([n]) => `new ${n}()`).join(', ')}];`)}\n\n{#each objects as o}\n\t<button onclick={() => o.count++}>{Object.keys(o).join(' ')}: {o.count}</button>\n{/each}\n`
});

// ---- the forms at run time ---------------------------------------------------------------------

/** The public keys of the forms, as class element keys and as members. @type {Array<[string, string, string]>} */
const KEYS = [['x', 'x', '.x'], ['aria-pressed', "'aria-pressed'", "['aria-pressed']"], ['0', '0', '[0]']];
/** @type {Array<[string, string]>} */
const FORMS = ['$state', '$state.raw'].flatMap((r, i) => /** @type {Array<[string, string]>} */ ([
	[`Body${i}`, KEYS.map(([, k], j) => `${k} = ${r}(${j});`).join('\n')],
	[`Ctor${i}`, ctor(`const base = 0;\n${KEYS.map(([, , m], j) => `this${m} = ${r}(base + ${j});`).join('\n')}`)]
]));
cases.push({
	name: 'forms-reactive',
	spec: [R('forms'), R('constructor-position')],
	description: 'what each form declares is a state field: an assignment of the member updates the template',
	file: 'main.svelte',
	runtime: 'forms',
	source: `${script(`${FORMS.map(([n, b]) => cls(b, `class ${n}`)).join('\n\n')}\n\nconst objects = [${FORMS.map(([n]) => `new ${n}()`).join(', ')}];`)}\n\n{#each objects as o}\n${KEYS.map(([, , m]) => `\t<button onclick={() => (o${m} += 10)}>{o${m}}</button>`).join('\n')}\n{/each}\n`
});

// ---- output ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
let count = 0;
const names = new Set();
const outs = model('pkg-04-state-04', cases.map((c) => inputOf(c.file, c.source)));
cases.forEach((c, i) => {
	if (names.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	names.add(c.name);
	if (outs[i].error) throw new Error(`${c.name}: ${outs[i].error}\n${c.source}`);
	const errors = [...new Set(/** @type {any[]} */ (outs[i].diagnostics).filter((d) => d.severity === 'error').map((d) => d.code))];
	if (errors.length > 1) throw new Error(`${c.name}: errors of several codes: ${errors.join(', ')}`);
	let kind = `kind: '${errors.length ? 'compile-error' : 'compile'}'${errors.length ? `,\n\terror: { code: ${JSON.stringify(errors[0])} }` : ''}`;
	if (c.runtime) {
		const html = (/** @type {number} */ n) => (c.runtime === 'forms' ? FORMS : OWN).map(([name]) => {
			const k = outs[i].classes.find((/** @type {any} */ x) => x.name === name);
			if (c.runtime === 'forms') return KEYS.map(([key], j) => `<button>${j + (k.reads[key] === 'state' ? 10 * n : 0)}</button>`).join('');
			// a click changes what is shown if the state field is read
			return `<button>${k.own.join(' ')}: ${1 + (k.reads.count === 'state' ? n : 0)}</button>`;
		}).join('');
		kind = `kind: 'runtime',${c.runtime === 'own' ? `
	// on the server the own properties are implementation-defined (Annex E, state)
	modes: ['client'],` : ''}
	html: ${JSON.stringify(html(0))},
	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, ${JSON.stringify(html(1))});
	}`;
	}
	files.set(`${c.name}/${c.file}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/04-state-04.js from the Lean model
// (formal/lean/SvelteStatic/Pkg04State04*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	${kind}
});
`
	);
	count++;
});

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
