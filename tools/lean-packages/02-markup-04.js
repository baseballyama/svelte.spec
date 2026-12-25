#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-04) for the syntax of attributes and
 * the classification of elements (sec-attributes-syntax, sec-attribute-values,
 * sec-element-classification), the work package 02-markup-04, from the Lean model of the syntax
 * (formal/lean/SvelteSyntax, Annex D.4): `svelte-model ast` runs `Build.construct`, the function that the
 * theorems of Pkg02Markup04*.lean are about.
 *
 * - Runtime cases: a test compares the DOM tree of the component (names, attributes with their values,
 *   texts) with the tree of the model. The expressions of the cases are evaluated here, with the values of
 *   SCOPE, which the script of each component declares. An element that the model classifies as a component
 *   is expected as what Child.svelte renders for its props: `<b data-child>` with the props as attributes.
 *   The cases do not set `runes`, because runes mode does not allow unquoted values with an expression and
 *   other text (attr.unquoted-sequence).
 * - Error cases: source texts that the model does not match, with its code.
 *
 * The script also compares, for the runtime cases and for tables of start tags (every two items with every
 * separator, values, names, directives, tag names), the elements of the model with those of `parse` of the
 * reference, and stops if they differ: the kind, the name and the span of every item, the texts and the
 * expressions of its value with their spans, the class of the element and where it ends. A source text that
 * one of them rejects must be rejected by both; the codes are compared for the error cases only, because
 * those of `ast` are not complete (attr.value.empty-unquoted and markup.error.expression-runs-on, which
 * 02-markup-01 tests). A source text that breaks another rule that the parser of the reference checks
 * (OTHER_RULES) is not compared. The end of an item without a value is not compared: the reference does not
 * count the white space after it, which `Attribute` of the grammar includes.
 *
 *   node tools/lean-packages/02-markup-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { astItem, runAst } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-02-markup-04');
const check = process.argv.includes('--check');

const CAPITALIZED = 'markup.classify.component-capitalized';
const DOTTED = 'markup.classify.component-dotted';
const CUSTOM = 'markup.classify.custom-element';
const REGULAR = 'markup.classify.regular';
const SEPARATOR = 'attr.syntax.separator';
const COMMENTS = 'attr.syntax.comments';
const NAME = 'attr.syntax.name';
const EQUALS = 'attr.syntax.equals-whitespace';
const DIRECTIVE = 'attr.syntax.directive-precedence';
const SHORTHAND = 'attr.syntax.shorthand';
const SPREAD = 'attr.syntax.spread';
const QUOTED = 'attr.value.quoted';
const UNQUOTED = 'attr.value.unquoted';
const SLASH = 'attr.value.slash';
const EXPRESSION = 'attr.value.expression';

/** The values that the expressions of the cases read. */
const SCOPE = { x: 'X', y: 'Y', yes: true, o: { title: 'T', 'data-s': 'S' }, noop: () => {} };
const DECLARE = `const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};`;
const CHILD = `<script>\n\tlet { children, ...props } = $props();\n</script>\n\n<b data-child="" {...props}>{@render children?.()}</b>\n`;
const IMPORT = `import Child from './Child.svelte';`;

/** @typedef {{ name: string, spec: string[], description: string, script?: string, source: string }} Case */
/** @type {Case[]} */
const CASES = [
	{ name: 'separator', spec: [SEPARATOR, SHORTHAND, SPREAD], description: 'Attributes without white space between them, after a quoted value, a shorthand, a spread attribute, an attach tag and a directive', source: `<p a="1"b='2'c='{x}'{x}{y}{...o}d {...{ m: 1 }}e="{y}"{@attach noop}f='3'class:k="{yes}"style:color='red'g></p>` },
	{ name: 'separator-component', spec: [SEPARATOR, CAPITALIZED], description: 'Attributes without white space between them on a component', script: IMPORT, source: `<Child a="1"b='2'{x}{y}{...o}c="{x}"d="4">z</Child>` },
	{ name: 'comments', spec: [COMMENTS], description: 'Line and block comments before, between and after attributes, with text that looks like attributes, quotes, `>`, `/>` or tags, and without white space around them', source: `<p // one > " ' {\n\ta="1" /* > " ' { // */b='2'/**/{x}//{y} />\n/*\n * c="3"\n */ {...o} // d="4" */\n\te="5"/* 6 */></p><i/*a*//><u//b\n>/* text */ // text</u>` },
	{ name: 'comments-component', spec: [COMMENTS], description: 'Comments between the attributes of a component', script: IMPORT, source: `<Child // a="1"\n\t/* {x} */ {y}/*\n*/{...o}//\n/>` },
	{ name: 'name', spec: [NAME], description: 'Attribute names with `<`, a grave accent, `,`, `:`, `_`, `-`, `.`, digits and letters that are not ASCII', source: '<p a,<`="1" b<c=\'2\' ,=3 `d {x} :e=4 _f-g.h1="5" é:ü=6 <=7></p>' },
	{ name: 'equals-whitespace', spec: [EQUALS], description: 'Spaces, tabs and line feeds around `=`, in front of quoted and unquoted values and expressions', source: `<p a = "1" b\n=\n'2' c= 3 d ={x} e\t=\t{x}{y} f  g = "{x}" h\n\n\t= {'5'}\n></p>` },
	{ name: 'directive-prefix', spec: [DIRECTIVE], description: 'Directives of every kind that an element can have, and attributes with other prefixes, among them prefixes that only begin like one or differ in case', script: `let el = $state();\n\tconst t = () => ({ duration: 0 });`, source: `<p class:k={yes} style:color="red" use:noop bind:this={el} on:click={noop} transition:t></p><p in:t out:t x:a="1" usex:b="2" clas:c="3" classs:d='4' :e=5 xon:f={x} usE:g></p>` },
	{ name: 'shorthand', spec: [SHORTHAND], description: 'A shorthand, with and without white space, and the attribute that it is equivalent to, on elements and components', script: IMPORT, source: `<p {x}{ y } {\n\tyes\n}></p><p x={x} y={y} yes={yes}></p><Child {x} { y }/><Child x={x} y={y}/>` },
	{ name: 'spread', spec: [SPREAD, EXPRESSION], description: 'Spread attributes with white space, comments and expressions that contain braces; a later attribute has precedence', script: IMPORT, source: `<p {...o}></p><p { ...o } title="U"></p><p title="U" {\n\t...o\n}></p><p {...{ a: '}' }}{...yes ? { b: '{' } : {}}{.../* } */ { c: '...' }}></p><Child {...o} { ...{ title: 'V' } }/>` },
	{ name: 'quoted', spec: [QUOTED, EXPRESSION], description: 'Quoted values with white space, `<`, `>`, `=`, `/>` and the other quote, and with the same quote in an expression', source: `<p a="< > = ' \` / />" b='" > = <i>' c="1\n\t2 " d="{'"'}" e='{"'"}{\`'\`}' f="" g='' h="a{x} b{y}>" i="{x}" j="}" k=" {x} "></p>` },
	{ name: 'unquoted', spec: [UNQUOTED, EXPRESSION], description: 'Unquoted values with `/`, `,`, `}`, `:`, character references and expressions, which end at white space, `>` or `/>`', source: `<p a=1 b=x/y c=a,b:c d=} e={x}/{y} f={x}g{y} g=a&amp;b h=//c i=/d\n\tj={x}{y}></p><i a=b/><i a=b/{x}/><i a={x}/>` },
	{ name: 'unquoted-ends', spec: [UNQUOTED, NAME, SEPARATOR], description: 'An unquoted value ends in front of `<` and of a grave accent, which begin the name of the next attribute', source: '<p a=1<b="2" c=3`d=4 e={x}<f g={y}`h={x}></p>' },
	{ name: 'directive-value', spec: [QUOTED, UNQUOTED, EXPRESSION, EQUALS], description: 'The value of a directive is read like that of an attribute: quoted values with white space, `>`, `=` and the other quote, unquoted values, and white space around `=`', source: `<p style:--a = "b > '=' c"></p><p style:--a\n=\t'{x} "=>" {y}'k></p><p style:--a=b/c,{x}/{y}></p><p class:k = "{yes}"l class:m={ '}' }></p>` },
	{ name: 'slash-directive', spec: [SLASH], description: 'The value `/` of a directive in front of `>`: the element is not self-closing', source: `<p style:--a=/>1</p><p style:--b = />2</p>` },
	{ name: 'slash', spec: [SLASH, UNQUOTED], description: 'The value `/` in front of `>`: the element is not self-closing', source: `<p a=/>1</p><i b = />2</i><u c=a/>3<s d=/ >4</s><input e=/>5` },
	{ name: 'slash-component', spec: [SLASH], description: 'The value `/` in front of `>` on a component, which has content', script: IMPORT, source: `<Child a=/>1</Child><Child a={x}/>2` },
	{ name: 'expression', spec: [EXPRESSION], description: 'Expressions in values with braces in strings, templates, regular expressions, comments, objects and functions', source: `<p a={'}'} b={{ k: '}' }.k} c={\`\${'}'}{\`} d="{'}"'}" e={/[}]/.source} f={/* } */ x} g={x // }\n} h={(() => { return '>'; })()} i={1 > 0 ? 'a' : "b"} j=p{x}q{'{'}r k="{ '{' }{'"' + "'"}s"></p>` },
	{ name: 'component-capitalized', spec: [CAPITALIZED], description: 'Tag names that begin with an uppercase letter and have only identifier code points and `.`, also with letters that are not ASCII, `_`, `$` and digits', script: `${IMPORT}\n\tconst C = Child, C_1$ = Child, Éa = Child, Ns = { b: Child, B: { c: Child } };`, source: `<C a="1"/><C_1$ a="2">t</C_1$><Éa a="3"/><Ns.b a="4"/><Ns.B.c a="5">u</Ns.B.c>{#if yes}<i><C a="6"/></i>{/if}` },
	{ name: 'component-dotted', spec: [DOTTED], description: 'Dotted tag names that begin with a lowercase letter are components, also with the name of an element', script: `${IMPORT}\n\tconst ns = { b: Child, c: { D_1: Child } }, div = { p: Child }, é = { ü: Child };`, source: `<ns.b a="1"/><ns.c.D_1 a="2">t</ns.c.D_1><div.p a="3"/><é.ü a="4"/><div>{#if yes}<ns.b a="5"/>{/if}</div>` },
	{ name: 'custom-element', spec: [CUSTOM], description: 'Tag names that begin with an uppercase letter and have a `-` are regular elements, also if their parts are components in scope', script: `${IMPORT}\n\tconst A = Child, b = Child;`, source: `<A-b a="1">t</A-b><A-b.c a="2"></A-b.c><Child-x a="3"></Child-x><div><A a="4"/></div>` },
	{ name: 'regular', spec: [REGULAR], description: 'Lowercase tag names are regular elements, also if a component with this name is in scope', script: `${IMPORT}\n\timport foo from './Child.svelte';\n\tconst p = Child, b1 = Child, cHILD = Child;`, source: `<foo a="1">t</foo><p a="2">u</p><b1 a="3"></b1><cHILD a="4"></cHILD>{#each [Child] as span}<span a="5">v</span>{/each}<foo-bar a="6"></foo-bar>` }
];

/** @typedef {{ name: string, spec: string[], description: string, source: string }} ErrorCase */
/** @type {ErrorCase[]} */
const ERRORS = [
	{ name: 'error-unquoted-continues', spec: [SEPARATOR, UNQUOTED], description: 'The `}` of an expression does not end an unquoted value: the `=` after more text is not part of an attribute', source: `<p a={x}b="y"></p>` },
	{ name: 'error-unquoted-quote', spec: [UNQUOTED], description: 'A quote ends an unquoted value and begins no attribute', source: `<p a=1"2"></p>` },
	{ name: 'error-unquoted-equals', spec: [UNQUOTED], description: '`=` ends an unquoted value and begins no attribute', source: `<p a=b=c></p>` },
	{ name: 'error-quoted-end', spec: [QUOTED], description: 'The other quote does not end a quoted value', source: `<p a="1'></p>` },
	{ name: 'error-shorthand', spec: [SHORTHAND], description: 'Braces with an expression that is not an identifier are no shorthand', source: `<p {x.y}></p>` },
	{ name: 'error-equals-comment', spec: [EQUALS, COMMENTS], description: 'Only white space can be in front of `=`', source: `<p a /* b */ = "1"></p>` },
	{ name: 'error-comment-end', spec: [COMMENTS], description: 'A line comment ends at the end of the line, not at `>`', source: `<p // a></p>` },
	{ name: 'error-slash-end', spec: [SLASH], description: 'An element with an attribute `a=/>` needs an end tag', source: `<p a=/>` },
	{ name: 'error-expression-end', spec: [EXPRESSION], description: 'A `}` in a string does not end an expression', source: `<p a={'}></p>` }
];

// ---- the elements of the model and of the reference ---------------------------------------------------
/** @param {any} n */
const kindOf = (n) => /** @type {[string, any]} */ (Object.entries(n)[0]);
/** @param {any} n */
const boxOf = (n) => /** @type {any} */ (Object.values(kindOf(n)[1])[0]);

/** A value of the model: `null`, or its texts and expressions with their spans. @param {any} v */
function modelValue(v) {
	if (v === null || v === 'boolean') return null;
	const [kind, box] = kindOf(v);
	// the reference gives the span of the name for the value of a shorthand
	if (kind === 'expression') return [box.shorthand ? ['shorthand', box.expr.span.start, box.expr.span.stop] : ['expression', box.span.start, box.span.stop]];
	return box.chunks.map((/** @type {any} */ c) => (c.text ? ['text', c.text.span.start, c.text.span.stop, c.text.raw, c.text.data] : ['expression', c.expression.span.start, c.expression.span.stop]));
}
/** The value of a directive other than `style:`, of which the tree of the reference has the expression only.
 *  @param {any} v */
function directiveValue(v) {
	const [kind, box] = kindOf(v);
	const js = kind === 'expression' ? box.expr : box.chunks[0].expression?.expr;
	return js ? ['value', js.span.start, js.span.stop] : ['value'];
}
/** @param {any} item */
function modelItem(item) {
	const [kind, box] = kindOf(item);
	if (kind === 'spread' || kind === 'attach') return [kind, box.span.start, box.span.stop];
	const v = /** @type {any} */ (Object.values(box)[0]);
	const value = modelValue(v.value);
	const name = kind === 'attribute' ? kind : v.kind.replace('_', '');
	return [name, v.span.start, value && v.span.stop, v.name, v.modifiers ?? [], ['attribute', 'style'].includes(name) ? value : value && directiveValue(v.value)];
}
/** @param {any} n @returns {any} */
function modelNode(n) {
	const [kind] = kindOf(n);
	const v = boxOf(n);
	if (kind === 'element') return [v.form, v.name, v.span.start, v.span.stop, v.attributes.map(modelItem), v.children.map(modelNode)];
	return kind === 'ifBlock' ? v.branches[0].body.map(modelNode) : kind === 'eachBlock' ? v.body.map(modelNode) : 'other';
}

/** @param {any} v @param {string} source */
function referenceValue(v, source) {
	if (v === true || v == null) return null;
	const list = Array.isArray(v) ? v : [v];
	return list.map((c) => (c.type === 'Text' ? ['text', c.start, c.end, c.raw, c.data] : [source[c.start] === '{' ? 'expression' : 'shorthand', c.start, c.end]));
}
/** @type {Record<string, string>} */
const DIRECTIVES = { BindDirective: 'bind', OnDirective: 'on', ClassDirective: 'class', StyleDirective: 'style', UseDirective: 'use', AnimateDirective: 'animate', LetDirective: 'let' };
/** @param {any} a @param {string} source */
function referenceItem(a, source) {
	if (a.type === 'SpreadAttribute' || a.type === 'AttachTag') return [a.type === 'AttachTag' ? 'attach' : 'spread', a.start, a.end];
	if (a.type === 'Attribute') {
		const value = referenceValue(a.value, source);
		return ['attribute', a.start, value && a.end, a.name, [], value];
	}
	const kind = DIRECTIVES[a.type] ?? (a.intro && a.outro ? 'transition' : a.intro ? 'in' : 'out');
	/** @type {any} */
	let value;
	if (kind === 'style') value = referenceValue(a.value, source);
	else {
		// the directive has the expression only; the value of the source text is needed, not the implied one
		const equals = source.slice(a.start, a.end).match(/^[^\s/>"'=]+\s*=\s*/);
		value = equals ? (a.expression ? ['value', a.expression.start, a.expression.end] : ['value']) : null;
	}
	return [kind, a.start, value && a.end, a.name, a.modifiers ?? [], value];
}
/** @param {any} n @param {string} source @returns {any} */
function referenceNode(n, source) {
	if (n.type === 'RegularElement' || n.type === 'Component') {
		return [n.type === 'Component' ? 'component' : 'regular', n.name, n.start, n.end, n.attributes.map((/** @type {any} */ a) => referenceItem(a, source)), n.fragment.nodes.map((/** @type {any} */ c) => referenceNode(c, source))];
	}
	const body = n.type === 'IfBlock' ? n.consequent : n.type === 'EachBlock' ? n.body : null;
	return body ? body.nodes.map((/** @type {any} */ c) => referenceNode(c, source)) : 'other';
}
/** Rules on names and values of directives, tag names and duplicate attributes, which are not part of the
 *  grammar (attr.duplicate, markup.name.invalid and the clauses of the directives). */
const OTHER_RULES = ['directive_invalid_value', 'directive_missing_name', 'attribute_duplicate', 'tag_invalid_name'];
/** @param {string} source @returns {any} the nodes, or the code of the error */
function reference(source) {
	try {
		return /** @type {any} */ (parse(source, { modern: true })).fragment.nodes.map((/** @type {any} */ n) => referenceNode(n, source));
	} catch (e) {
		return /** @type {any} */ (e).code;
	}
}
// ---- the tables ------------------------------------------------------------------------------------------
/** @type {string[]} */
const TABLE = [];
const ITEMS = [`{x}`, `{ x\n}`, `{...x}`, `{ ...x }`, `{@attach x}`, `n`, `n="1"`, `n='{x}'`, `n=""`, `n=1`, `n={x}`, `n={x}1`, `n=/`, `on:n={x}`, `on:n="{x}"`, `on:n`, `style:n="1"`, `style:n=1`, `class:n`, `x:n="1"`];
const BETWEEN = ['', ' ', '\n', '/**/', '//\n', ' // > \n ', '/* > */ ', '/', ',', '=', '<'];
for (const a of ITEMS) {
	for (const b of ITEMS) for (const s of BETWEEN) TABLE.push(`<p ${a}${s}${b.replace(/\bn\b/, 'm').replace(/\bx\b/, 'y')}>t</p>`);
	for (const end of ['>t</p>', '/>t', ' />t', '/ >t</p>', '//\n>t</p>', '/**//>t', '/* >t</p>', '// >t</p>', '']) TABLE.push(`<p ${a}${end}`, `<C ${a}${end.replace('/p', '/C')}`);
}
for (const v of [`"`, `'`, `"1`, `"'"`, `'"'`, `"{'"'}"`, `"{x}"`, `"{x}{y}"`, `"{x} {y}"`, `" "`, `"<>=/"`, '`1`', '1`', '/', '//', '/1', '1/', '1/2', '/{x}', '{x}/', '{x}//', '{x}{y}', '{x}1{y}', '{ x }', '{x', '{}', '{ }', '}', '1}', '<', '1<', '>', '1>', '=', '1=', '1"', `1'`, '&amp;', '"&amp;&lt"', '&lt1', ',', '\u00a0', '1\u00a02', '{x}\u00a0', '']) {
	for (const equals of ['=', ' = ', '\n=', '=\t\n']) for (const end of ['>t</p>', ' m>t</p>', '/>t', '\n/>t']) TABLE.push(`<p n${equals}${v}${end}`, `<p style:n${equals}${v}${end}`, `<p on:n${equals}${v}${end}`);
}
for (const name of ['a', 'a,b', 'a<b', '<', '`', 'a`', ',', 'a{', 'a{x}', 'a}', '}', '-', '1', '.', 'a.b', 'é', '\ud83d\ude00', ':', ':a', 'a:', 'a:b', 'a|b', '|', '@', '#', '$a', 'a&amp;', '\\', '[a]', '(a)', 'a\u00a0b', '\u2028', 'a\0', '!', '?', 'ON:a', 'on', 'on:', 'on:a:b', 'on :a', 'onx:a', 'xon:a', 'svelte:a', 'xml:lang', 'xlink:href']) {
	for (const rest of ['', '="1"', ' = 1', '={x}', '"1"', '/', ' b', '{x}']) TABLE.push(`<p ${name}${rest}>t</p>`);
}
for (const prefix of ['bind', 'on', 'class', 'style', 'use', 'transition', 'in', 'out', 'animate', 'let', 'Bind', 'binds', 'inn', 'outer', 'st', 'ref', 'slot', 's']) {
	for (const rest of ['a', 'a|b', 'a|b|c', 'a.b', 'a-b', 'a:b', '--a', 'a,<`', '']) for (const v of ['', '={x}', '="{x}"', ' = {x}', '=/']) TABLE.push(`<p ${prefix}:${rest}${v}>t</p>`);
}
for (const tag of ['A', 'a', 'Ab', 'aB', 'A1', 'A_', 'A$', 'A.b', 'a.b', 'a.B', 'a.b.c', 'A.b.c', 'A-b', 'A:b', 'a:b', 'a-b', 'A-b.c', 'A.b-c', 'a.b-c', 'a-b.c', 'A.', 'a.', 'A..b', 'a..b', '_a', '$a', '_a.b', '$a.b', '_A', 'É', 'é', 'é.a', 'Éa', '\u01c5', '\u01c5a', 'a\u00aa', 'A\u200cb', 'a1.b', 'a.1', 'A.1', 'aé.b', '\u{10400}', '\u{10428}.a', '\u4e00', '\u4e00.a', 'svelte', 'svelte.a', 'Svelte', 'A!', 'A,b', 'a,b', 'A/', 'a"b', '1a', '1.a', '.a', '-a', 'a.$b']) {
	TABLE.push(`<${tag}></${tag}>`, `<${tag} n={x}/>`, `<${tag}>`, `<div>{#if x}<${tag}\n/>{/if}</div>`);
}

const wrap = (/** @type {Case} */ c) => `<script>\n\t${[c.script, DECLARE].filter(Boolean).join('\n\t')}\n</script>\n\n${c.source}\n`;
const sources = CASES.map(wrap);
const out = await runAst([...sources, ...ERRORS.map((c) => c.source)].map((s) => astItem(s)));
const table = await runAst(TABLE.map((s) => astItem(s)));
const compared = [...sources.map((s, i) => [s, out[i]]), ...ERRORS.map((c, i) => [c.source, out[CASES.length + i]]), ...TABLE.map((s, i) => [s, table[i]])];
let differences = 0;
let skipped = 0;
/** The spans of the model count code points, those of the reference UTF-16 code units.
 *  @param {any} n @param {number[]} units @returns {any} */
const inUnits = (n, units) => (typeof n === 'number' ? units[n] : Array.isArray(n) ? n.map((x) => inUnits(x, units)) : n);
/** @param {string} s */
function unitsOf(s) {
	const units = [0];
	for (const c of s) units.push(/** @type {number} */ (units.at(-1)) + c.length);
	return units;
}
for (const [source, result] of compared) {
	const ref = reference(source);
	if (OTHER_RULES.includes(ref)) {
		skipped++;
		continue;
	}
	const model = result.ok ? inUnits(result.component.fragment.map(modelNode), unitsOf(source)) : result.error.code;
	if (isDeepStrictEqual(model, ref)) continue;
	if (typeof model === 'string' && typeof ref === 'string' && !ERRORS.some((c) => c.source === source)) continue;
	differences++;
	console.error(`the model and the reference differ for ${JSON.stringify(source)}:\n${JSON.stringify(model)}\n${JSON.stringify(ref)}`);
}
if (differences) throw new Error(`${differences} of ${compared.length} source texts differ`);

// ---- the DOM tree of a tree of the model ---------------------------------------------------------------
/** @param {any} js @returns {any} */
const evaluate = (js) => new Function(...Object.keys(SCOPE), `return (${js.text}\n)`)(...Object.values(SCOPE));
/** @param {any} v */
function valueOf(v) {
	if (v === null || v === 'boolean') return true;
	const [kind, box] = kindOf(v);
	if (kind === 'expression') return evaluate(box.expr);
	if (box.chunks.length === 1 && box.chunks[0].expression) return evaluate(box.chunks[0].expression.expr);
	return box.chunks.map((/** @type {any} */ c) => (c.text ? c.text.data : evaluate(c.expression.expr))).join('');
}
/** The attributes of an element or the props of a component. @param {any[]} items @param {boolean} props */
function attributesOf(items, props) {
	/** @type {Record<string, any>} */
	const all = {};
	/** @type {string[]} */
	const classes = [];
	const spread = items.some((i) => kindOf(i)[0] === 'spread');
	for (const item of items) {
		const [kind, box] = kindOf(item);
		if (kind === 'spread') Object.assign(all, evaluate(box.expr));
		// `name` is an empty attribute, but the value `true` where the attributes are an object at run time
		else if (kind === 'attribute') all[box.a.name] = box.a.value === 'boolean' && !props && !spread ? '' : valueOf(box.a.value);
		else if (kind === 'directive' && box.d.kind === 'class_' && valueOf(box.d.value)) classes.push(box.d.name);
		else if (kind === 'directive' && box.d.kind === 'style') all.style = `${box.d.name}: ${valueOf(box.d.value)};`;
	}
	if (classes.length) all.class = classes.join(' ');
	return Object.fromEntries(Object.entries(all).map(([k, v]) => [props ? k : k.toLowerCase(), String(v)]).sort(([a], [b]) => (a < b ? -1 : 1)));
}
/** The DOM nodes: `[name, attributes, ...content]`, or a text. @param {any[]} nodes @returns {any[]} */
function dom(nodes) {
	/** @type {any[]} */
	const list = [];
	for (const n of nodes) {
		const [kind] = kindOf(n);
		const v = boxOf(n);
		if (kind === 'text') v.data.trim() && list.push(v.data.trim());
		else if (kind === 'element') {
			const component = v.form === 'component';
			const attributes = attributesOf(v.attributes, component);
			list.push([component ? 'b' : v.name.toLowerCase(), component ? { 'data-child': '', ...attributes } : attributes, ...dom(v.children)]);
		} else list.push(...dom(kind === 'ifBlock' ? v.branches[0].body : v.body));
	}
	return list;
}

const header = `// Generated by tools/lean-packages/02-markup-04.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg02Markup04*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of CASES.entries()) {
	if (!out[i].ok) throw new Error(`${c.name}: the model does not match the source text: ${out[i].error.code}`);
	files.set(`${c.name}/main.svelte`, sources[i]);
	if (c.script?.includes(IMPORT)) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`${header}
/** The nodes: the text, or the name, the attributes and the content of an element. */
const expected = [
${dom(out[i].component.fragment).map((n) => `\t${JSON.stringify(n)}`).join(',\n')}
];

/** @param {ParentNode} parent @returns {any[]} */
const tree = (parent) =>
	[...parent.childNodes].flatMap((n) => {
		if (n.nodeType === 3) return n.nodeValue?.trim() || [];
		if (n.nodeType !== 1) return [];
		const el = /** @type {Element} */ (n);
		const attributes = [...el.attributes].map((a) => [a.name, a.value]).sort(([a], [b]) => (a < b ? -1 : 1));
		return [[el.localName.toLowerCase(), Object.fromEntries(attributes), ...tree(el)]];
	});

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
	test: ({ target, assert }) => assert.deepEqual(tree(target), expected),
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		assert.deepEqual(tree(root), expected);
	}
});
`
	);
}
for (const [i, c] of ERRORS.entries()) {
	const result = out[CASES.length + i];
	if (result.ok) throw new Error(`${c.name}: the model matches the source text`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(result.error.code)} }
});
`
	);
}

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, content] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === content) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
}
for (const f of existing) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${CASES.length + ERRORS.length} tests, ${compared.length - skipped} source texts compared with the reference, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
