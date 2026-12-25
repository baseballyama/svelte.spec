#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-03) for the syntax of text, comments,
 * expression tags and regular elements (sec-text-syntax, sec-comments-syntax, sec-expression-tag-syntax,
 * sec-elements-syntax, sec-void-elements, sec-raw-text-elements, sec-implicitly-closed-elements), the
 * work package 02-markup-03, from the Lean model of the syntax (formal/lean/SvelteSyntax, Annex D.4):
 * `svelte-model ast` runs `Build.construct`, the function that the theorems of Pkg02Markup03*.lean are
 * about.
 *
 * - Runtime cases: a test compares the whole DOM tree of the component (names, attributes, texts, the
 *   content of each element) with the tree of the model. The compile option `preserveWhitespace` keeps
 *   the texts as they are written. The expressions of the cases are evaluated here. Comments are only
 *   compared in the cases with `comments`, on the client: their server output is not specified.
 * - Error cases: source texts that the model does not match, with its code.
 *
 * The script also compares, for the runtime cases, for a table of start tags in open elements, and for
 * tables of void element names and of ends of comments and raw text, the tree of the model, with the
 * span of every node (and the start of every attribute), with the tree of `parse` of the reference, and
 * stops if they differ. For a source text with an error, it compares the codes. The tables have what
 * cannot be put in a DOM test, because the placement rules or the HTML parser do not allow it there.
 *
 * Some cases run on the client only, because the HTML parser does not give the tree of the component
 * for the server output: a `li` in a block in a `li`, a component with block content in a `p`. The case
 * void-case is in SVG, because the reference loses the content of `<bR>a</bR>` in HTML
 * (sec-annex-f-void-case, test 02-markup/void-case-content).
 *
 *   node tools/lean-packages/02-markup-03.js [--check]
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
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-02-markup-03');
const check = process.argv.includes('--check');

const TEXT = 'text.syntax.delimiters';
const COMMENT = 'markup.comment.syntax';
const EXPR = 'markup.expression-tag.syntax';
const ELEMENT = 'markup.element.syntax';
const SPACE = 'markup.element.end-tag-whitespace';
const CASE = 'markup.element.end-tag-case';
const VOID = 'markup.void.no-content';
const VOID_CASE = 'markup.void.case-sensitive';
const SELF = 'markup.self-closing.empty';
const RAW = 'markup.raw-text.content';
const AREA = 'markup.textarea.content';
const START = 'html.autoclose.start-tag';
const DIRECT = 'html.autoclose.direct-only';
const END = 'html.autoclose.end-tag';

/**
 * @typedef {{ name: string, spec: string[], description: string, source: string, modes?: string[],
 *   comments?: boolean, child?: string }} Case
 */

/** The names of the elements that close a `p` and can follow it in a custom element. */
const CLOSE_P = ['address', 'article', 'aside', 'blockquote', 'div', 'dl', 'fieldset', 'footer', 'form', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'header', 'hgroup', 'main', 'menu', 'nav', 'ol', 'p', 'pre', 'section', 'ul'];
const NOT_CLOSE_P = ['a', 'b', 'button', 'label', 'span', 'svg', 'x-p'];
const CHILD = `<script>\n\tlet { children } = $props();\n</script>{@render children()}\n`;

/** @type {Case[]} */
const CASES = [
	{ name: 'delimiters', spec: [TEXT], description: '`>` and `}` in text, `<` and `{` written as character references and in expression tags, and a tag directly after a text', source: `<p>a > b } c >= }} -> }<i>></i>}</p><p>&lt;i&gt; &#60;b&#62; &#123;x&#125; &lt;!-- --></p><p>{'{'}{'<i>'}{'}'}></p>` },
	{ name: 'comment-end', spec: [COMMENT], description: 'A comment ends at the first `-->`: the text and the elements after it are not part of it', source: `<p>a<!---->b<!-- -- > - -> <i>{x}</i> {#if --->c<!--<!-- -->d --><!--->--><b>e</b><!--</p>-->f</p>` },
	{ name: 'comment-data', spec: [COMMENT], description: 'The data of comments is the text up to the first `-->`, also if it is empty or has `--`, `{` or `<` (client only: the server output of comments is not specified)', source: `<p><!----><!-- -- > - -> <i>{x}</i> {#if --->a<!--<!-- -->b<!----->c<!-- &amp;\n--></p>`, modes: ['client'], comments: true },
	{ name: 'expressions', spec: [EXPR], description: 'Expression tags with white space, comments, sequence expressions, and expressions that contain `}`, `{`, `<` or `>`', source: ['{ 1 }', `{\n\t'a'\n}`, '{1, 2}', '{ (1, 2), 3 }', '{/* } */ 4}', `{// }\n'b' // }\n}`, '{(/[}]/).source}', '{ /* c */ /[{]</.source /* d */ }', '{{ a: 5 }.a}', `{(() => { return '</p>'; })()}`, '{`}${`{${6}`}`}', '{((a) => a)(7)}', '{8 > 7 ? 1 < 2 : 0}', '{typeof function () {}}', `{[1, 2].map((x) => { return x * 2; }).join('}')}`, '{new (class { a = 9; })().a}'].map((e) => `<p>[${e}]</p>`).join('\n') },
	{ name: 'elements', spec: [ELEMENT], description: 'Elements with a start tag, attributes, content and an end tag, nested in each other and next to each other', source: `<div title="a>b" lang='<'\n><p id=x>1<b class="c" data-a >2</b><i></i>3</p\t><x-y a:b="4">5<x-y>6</x-y></x-y></div>7<h1 data-b="</h1>">8</h1>` },
	{ name: 'end-tag-whitespace', spec: [SPACE], description: 'White space between the name and the `>` of an end tag', source: `<div><p>a</p ><b>b</b\n><i>c</i\t\n ><x-y>d</x-y\n\n></div  >e` },
	{ name: 'void', spec: [VOID], description: 'Void elements whose start tag ends with `>` or `/>`, with and without attributes: what follows is not their content', source: `<div>${['area', 'base', 'br', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'param', 'source', 'track', 'wbr'].map((n, i) => `<${n}>${i}<${n} data-a="1"/><b>${i}</b>`).join('')}</div>` },
	{ name: 'void-case', spec: [VOID_CASE], description: 'Names that match a void element name only when the case is ignored have content and an end tag (in SVG, where the HTML parser gives them content)', source: `<svg><iNPUT>a</iNPUT><wbR>b</wbR><lINK><g>c</g></lINK><tracK>d</tracK></svg>` },
	{ name: 'self-closing', spec: [SELF], description: 'Self-closing elements of any name have no content: the nodes after them are their siblings', source: `<div>${['div', 'p', 'span', 'x-y', 'textarea', 'li', 'b', 'section'].map((n, i) => `<${n}/>${i}<${n} data-a="1" /><i>${i}</i>`).join('')}</div>` },
	{ name: 'self-closing-raw', spec: [SELF, RAW], description: 'Self-closing nested style and script elements have no content: what follows is markup', source: `<div><style/><b>{1}</b><script type="text/plain" /><i>{'a'}</i></div>` },
	{ name: 'raw-text', spec: [RAW], description: 'The content of nested style and script elements up to the exact end tag is one text: no elements, comments, expression tags or character references', source: `<div><style>a { b: "{c}<b>&amp;</b></styles></sty" }</style><script type="text/plain">{a} <i>b</i> &lt; </scripts> </style> {#if</script>c</div>` },
	{ name: 'textarea', spec: [AREA], description: 'The content of a textarea is text and expression tags: element and comment syntax, and names that only begin like the end tag, are text', source: `<textarea><b>{1}</b><!--{2}--></textareas></textarea/></ textarea></p>}{'</textarea>'}</textarea>a<textarea>{3}</textarea>b` },
	{ name: 'textarea-end-tag', spec: [AREA], description: 'The end tag of a textarea: another case, white space and other text in front of `>`', source: `<div><textarea>a{1}</TEXTAREA>b<textarea>c{2}</textarea >d<textarea>e{3}</textArea\nx="{y}" / >f<textarea>g{4}</textarea\t<b></div>` },
	{ name: 'autoclose-li', spec: [START, DIRECT, END], description: 'Items that a start tag or the end tag of the list closes, with a nested list', source: `<ul>\n\t<li>a\n\t<li>b<ul><li>c<li>d</ul>e\n\t<li><b>f</b>\n</ul>g` },
	{ name: 'autoclose-dl', spec: [START, DIRECT, END], description: '`dt` and `dd` elements that a start tag closes, with a nested list', source: `<dl><dt>a<dt>b<dd>c<dl><dt>d<dd>e</dl>f<dd>g<dt>h</dl>i` },
	{ name: 'autoclose-ruby', spec: [START, END], description: '`rt` and `rp` elements that a start tag closes', source: `<ruby>a<rp>(<rt>b<rp>)<rp>c<rt>d<rt>e</ruby>f` },
	{ name: 'autoclose-select', spec: [START, END], description: '`option` and `optgroup` elements that a start tag closes', source: `<select><option>a<option>b<optgroup label="c"><option>d<option>e</optgroup><optgroup label="f"><option>g</select>h` },
	{ name: 'autoclose-table', spec: [START, DIRECT, END], description: 'Sections, rows and cells that a start tag closes, with a nested table: an end tag closes a cell and a row', source: `<table><thead><tr><th>a<td>b<th>c</thead><tbody><tr><td>d<td><table><tbody><tr><td>e<td>f</table>g</tr><tr><th>h</tbody><tbody><tr><td>i</tbody><tfoot><tr><td>j</table>k` },
	{ name: 'autoclose-sections', spec: [START, END], description: 'Table sections without open rows that a start tag closes', source: `<table><thead><tbody><tbody><tfoot><tbody></table><table><thead><tfoot></table>` },
	{ name: 'autoclose-p', spec: [START], description: 'Every start tag that closes a `p` and may follow it here', source: `<x-r>${CLOSE_P.map((n) => `<p>${n}<${n}>1</${n}>`).join('')}<p>hr<hr><p>table<table></table><p>a</p></x-r>` },
	{ name: 'autoclose-p-not', spec: [START, CASE], description: 'Start tags that do not close a `p`: other names, and another case', source: `<x-r>${NOT_CLOSE_P.map((n) => `<p>${n}<${n}>1</${n}>2`).join('')}</x-r><svg><p-a>a<DIV-a>b</DIV-a></p-a></svg>` },
	{ name: 'direct-only-block', spec: [DIRECT], description: 'A closing start tag in a block does not close the element around the block (client only: the HTML parser restructures the server output)', source: `<ul><li>a{#if true}<li>b<li>c</li>{/if}d<li>e{#key 1}<li>f</li>{/key}</ul>`, modes: ['client'] },
	{ name: 'direct-only-component', spec: [DIRECT], description: 'A closing start tag in a component does not close the element around the component (client only: the HTML parser restructures the server output)', source: `<script>\n\timport Child from './Child.svelte';\n</script>\n<div><p>a<Child><div>b</div><p>c<div>d</div></Child>e<div>f</div></div>`, modes: ['client'], child: CHILD },
	{ name: 'end-tag-closes', spec: [END], description: 'An end tag closes every open element inside the element that it names', source: `<div><section><p>a<b>b<i>c<u>d</section>e<b><i>f</b>g</div>h<div><span>i<b>j</span>k</div>` },
	{ name: 'end-tag-other', spec: [CASE, END], description: 'An end tag with another case applies to the enclosing element with that name', source: `<svg><gG><g><a>a</gG>b</svg>` }
];

/** @typedef {{ name: string, spec: string[], description: string, source: string }} ErrorCase */
/** @type {ErrorCase[]} */
const ERRORS = [
	{ name: 'error-end-tag-attribute', spec: [SPACE], description: 'An end tag with an attribute', source: `<p>a</p b>` },
	{ name: 'error-end-tag-expression', spec: [SPACE], description: 'An end tag with an expression', source: `<div><b>a</b {c}></div>` },
	{ name: 'error-end-tag-slash', spec: [SPACE], description: 'An end tag with a `/` after its name', source: `<p>a</p/>` },
	{ name: 'error-end-tag-space-slash', spec: [SPACE], description: 'An end tag with white space and a `/`', source: `<p>a</p />` },
	{ name: 'error-end-tag-case', spec: [CASE], description: 'An end tag with another case at the component root', source: `<p>a</P>` },
	{ name: 'error-end-tag-case-start', spec: [CASE], description: 'A start tag with an uppercase name and a lowercase end tag', source: `<div><sPAN>a</span></div>` },
	{ name: 'error-void-case', spec: [VOID_CASE], description: '`bR` is not a void element, so that it needs an end tag', source: `<bR>` },
	{ name: 'error-direct-only', spec: [DIRECT, END], description: 'The end tag of an element that a nested element does not close is needed', source: `<li>a<b><li>b</li></b>` }
];

// ---- the trees of the model and of the reference -----------------------------------------------------
/** @param {any} n */
const kindOf = (n) => /** @type {[string, any]} */ (Object.entries(n)[0]);
/** @param {any} span */
const at = (span) => [span.start, span.stop];

/** A node of the model with its span. @param {any} n @returns {any} */
function modelNode(n) {
	const [kind, box] = kindOf(n);
	const v = /** @type {any} */ (Object.values(box)[0]);
	if (kind === 'text') return ['Text', ...at(v.span), v.raw, v.data];
	if (kind === 'comment') return ['Comment', ...at(v.span), v.data];
	if (kind === 'expressionTag') return ['ExpressionTag', ...at(v.span)];
	if (kind === 'element') {
		const attributes = v.attributes.map((/** @type {any} */ a) => /** @type {any} */ (Object.values(kindOf(a)[1])[0])).map((/** @type {any} */ a) => [a.name, a.span.start]);
		return ['Element', ...at(v.span), v.name, attributes, v.children.map(modelNode)];
	}
	if (kind === 'ifBlock' && v.branches.length === 1 && v.alternate === null) return ['IfBlock', ...at(v.span), v.branches[0].body.map(modelNode)];
	if (kind === 'keyBlock') return ['KeyBlock', ...at(v.span), v.body.map(modelNode)];
	throw new Error(`unexpected node ${kind}`);
}
/** A node of the reference with its span. @param {any} n @returns {any} */
function referenceNode(n) {
	const head = [n.type, n.start, n.end];
	switch (n.type) {
		case 'Text': return [...head, n.raw, n.data];
		case 'Comment': return [...head, n.data];
		case 'ExpressionTag': return head;
		case 'RegularElement':
		case 'Component': return ['Element', n.start, n.end, n.name, n.attributes.map((/** @type {any} */ a) => [a.name, a.start]), n.fragment.nodes.map(referenceNode)];
		case 'IfBlock': return [...head, n.consequent.nodes.map(referenceNode)];
		case 'KeyBlock': return [...head, n.fragment.nodes.map(referenceNode)];
	}
	throw new Error(`unexpected node ${n.type}`);
}
/** @param {string} source @returns {any} the nodes, or the code of the error */
function reference(source) {
	try {
		return /** @type {any} */ (parse(source, { modern: true })).fragment.nodes.map(referenceNode);
	} catch (e) {
		return /** @type {any} */ (e).code;
	}
}

const OPEN = ['li', 'dt', 'dd', 'p', 'rt', 'rp', 'optgroup', 'option', 'thead', 'tbody', 'tfoot', 'tr', 'td', 'th', 'div', 'b', 'P', 'table', 'x-y'];
const NEXT = [...new Set([...OPEN, ...CLOSE_P, ...NOT_CLOSE_P, 'br', 'hr', 'img', 'center', 'details', 'dir', 'dialog', 'figcaption', 'figure', 'search', 'summary', 'plaintext', 'xmp', 'listing', 'colgroup', 'caption', 'Li', 'DIV', 'html', 'body', 'head', 'marquee', 'frameset', 'noscript', 'object'])];
const TABLE = OPEN.flatMap((p) => [
	...NEXT.map((c) => `<x-r><${p}>1<${c}>2</x-r>`),
	...NEXT.map((c) => `<x-r><${p}>1<i><${c}>2</i>3</x-r>`),
	`<x-r><${p}>1{#if a}<${p}>2{/if}3</x-r>`,
	`<x-r><${p}>1</x-r >`,
	`<${p}/><${p} >1</${p}\n>`,
	`<${p}>1</${p.toUpperCase()}>`
]);
/** The void element names: as written, self-closing, in a closable element, with an end tag, and with
 *  another case, where the element has content and needs an end tag. */
const VOID_NAMES = ['area', 'base', 'br', 'col', 'command', 'embed', 'hr', 'img', 'input', 'keygen', 'link', 'meta', 'param', 'source', 'track', 'wbr', '!doctype'];
for (const n of [...VOID_NAMES, 'brr', 'b', 'menuitem', 'frame', 'basefont', 'bgsound', '!doctypes', '!element']) {
	const other = n.slice(0, -1) + n.at(-1)?.toUpperCase();
	TABLE.push(
		`<x-r><${n}>1<${n} a />2<b>3</b></x-r>`,
		`<x-r><p>1<${n} a="b">2<li><${n}>3</x-r>`,
		`<x-r><${n}>1</${n}>2</x-r>`,
		`<x-r><${other}>1</x-r>`,
		`<x-r><${other}>1</${other}>2</x-r>`,
		`<x-r><${other}>1</${n}>2</x-r>`,
		`<${other}>`
	);
}
/** Comments, raw text and textareas with ends that only look like the end. */
TABLE.push(
	'<!---->a', '<!--->-->a', '<!-->a', '<!--', '<!--a--', '<!----!>-->a', '<!--a--->b', '<p><!--</p>--></p>',
	...['script', 'style'].flatMap((n) => ['', ' ', '\n', 'x', '/'].map((s) => `<x-r><${n}>{1}</${n}${s}></${n}>2</x-r>`)),
	...['script', 'style'].map((n) => `<x-r><${n}>1</${n.toUpperCase()}></${n}>2</x-r>`),
	...['', ' ', '\n', '\u00a0', 'x', '/', ' /', ' a="{b}"', '<', ' <'].flatMap((s) => [`<textarea>1</textarea${s}>2`, `<textarea>1{2}</TextArea${s}>3</textarea>4`]),
	'<textarea>1</ textarea></textarea>', '<textarea>1<!--</textarea>-->', `<textarea>{'</textarea>'}</textarea>1`
);

const out = await runAst([...CASES, ...ERRORS].map((c) => astItem(c.source)));
const table = await runAst(TABLE.map((s) => astItem(s)));
const compared = [...CASES.map((c, i) => [c.source, out[i]]), ...TABLE.map((s, i) => [s, table[i]])];
for (const [source, result] of compared) {
	const model = result.ok ? result.component.fragment.map(modelNode) : result.error.code;
	const ref = reference(source);
	if (!isDeepStrictEqual(model, ref)) throw new Error(`the trees of the model and of the reference differ for ${JSON.stringify(source)}:\n${JSON.stringify(model)}\n${JSON.stringify(ref)}`);
}

// ---- the DOM tree of a tree of the model ---------------------------------------------------------------
/** @param {string} js */
const evaluate = (js) => String(new Function(`return (${js}\n)`)());

/** The value of an attribute that is text. @param {any} a */
const attributeValue = (a) => (a.value.chunks ? a.value.chunks.chunks.map((/** @type {any} */ c) => c.text.data).join('') : '');

/** The DOM nodes of nodes: `[name, attributes, ...content]`, a String for texts that follow each other,
 *  and `{ comment }`. @param {any[]} nodes @param {boolean} comments @returns {any[]} */
function dom(nodes, comments) {
	/** @type {any[]} */
	const list = [];
	/** @param {string} s */
	const text = (s) => {
		if (typeof list.at(-1) === 'string') list.push(list.pop() + s);
		else if (s !== '') list.push(s);
	};
	for (const n of nodes) {
		const [kind, box] = kindOf(n);
		const v = /** @type {any} */ (Object.values(box)[0]);
		if (kind === 'text') text(v.data);
		else if (kind === 'expressionTag') text(evaluate(v.expr.text));
		else if (kind === 'comment') comments && list.push({ comment: v.data });
		else {
			const inside =
				kind === 'ifBlock' ? v.branches[0].body : kind === 'keyBlock' ? v.body : v.form === 'component' ? v.children : null;
			if (inside) for (const x of dom(inside, comments)) typeof x === 'string' ? text(x) : list.push(x);
			else
				list.push([
					v.name.toLowerCase(),
					Object.fromEntries(v.attributes.map((/** @type {any} */ a) => Object.values(kindOf(a)[1])[0]).map((/** @type {any} */ a) => [a.name, attributeValue(a)])),
					...dom(v.children, comments)
				]);
		}
	}
	return list;
}

const header = `// Generated by tools/lean-packages/02-markup-03.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg02Markup03*.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** The tree in lines: a node with elements inside has one line for each of its nodes.
 *  @param {any} v @param {string} indent @returns {string} */
function print(v, indent) {
	const flat = JSON.stringify(v);
	if (!Array.isArray(v) || !v.some(Array.isArray)) return flat;
	return `[\n${v.map((x) => `${indent}\t${print(x, indent + '\t')}`).join(',\n')}\n${indent}]`;
}

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of CASES.entries()) {
	if (!out[i].ok) throw new Error(`${c.name}: the model does not match the source text: ${out[i].error.code}`);
	if (out[i].component.source !== c.source) throw new Error(`${c.name}: the source text is changed`);
	const expected = dom(out[i].component.fragment, c.comments === true).filter((x) => typeof x !== 'string' || x !== '\n');
	const server = !c.modes || c.modes.includes('server');
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.child) files.set(`${c.name}/Child.svelte`, c.child);
	files.set(
		`${c.name}/test.js`,
		`${header}
/** The nodes: the text, or the name, the attributes and the content of an element. */
const expected = ${print(expected, '')};

/** @param {ParentNode} parent @returns {any[]} */
function tree(parent) {
	/** @type {any[]} */
	const list = [];
	for (const n of parent.childNodes) {
		if (n.nodeType === 1) {
			const el = /** @type {Element} */ (n);
			const attributes = Object.fromEntries([...el.attributes].map((a) => [a.name, a.value]));
			const { value } = /** @type {HTMLTextAreaElement} */ (el);
			list.push([el.localName.toLowerCase(), attributes, ...(el.localName === 'textarea' ? (value ? [value] : []) : tree(el))]);
		} else if (n.nodeType === 8) {
			${c.comments ? `list.push({ comment: n.nodeValue });` : `continue;`}
		} else if (typeof list.at(-1) === 'string') list.push(list.pop() + n.nodeValue);
		else if (n.nodeValue) list.push(n.nodeValue);
	}
	return list;
}

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
${c.modes ? `\tmodes: ${JSON.stringify(c.modes)},\n` : ''}	compileOptions: { runes: true, preserveWhitespace: true${c.comments ? ', preserveComments: true' : ''} },
	test: ({ target, assert }) => assert.deepEqual(tree(target).filter((x) => x !== '\\n'), expected)${
		server
			? `,
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		assert.deepEqual(tree(root).filter((x) => x !== '\\n'), expected);
	}`
			: ''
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
console.log(`${CASES.length + ERRORS.length} tests, ${compared.length} trees compared with the reference, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
