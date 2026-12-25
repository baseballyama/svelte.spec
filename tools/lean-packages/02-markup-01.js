#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-01) for the syntax errors of
 * chapter 02 (the work package 02-markup-01) from the Lean model of the syntax
 * (formal/lean/SvelteSyntax, Pkg02Markup01*.lean, Annex D.4).
 *
 * Each case is a source text with one error condition. `svelte-model syntax-code` gives its code
 * (`markupSyntaxCode` of Pkg02Markup01SelfClosing.lean over `syntaxCode`, the definition of the
 * theorems of Pkg02Markup01Codes.lean, Pkg02Markup01Tags.lean and Pkg02Markup01Ends.lean), which is the expected code of the test. `code` is the code that the
 * requirements of the case prescribe; the script fails if the model gives another one.
 *
 * A case whose error does not depend on what is around it is generated in the contexts of
 * `CONTEXTS`: at the component root, in an element, in a block and after other markup. `~` in a
 * source text marks the place of the error, for a reader only, and is removed.
 *
 *   node tools/lean-packages/02-markup-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, BIN } from '../lean-syntax/front.js';
import { selfClosing } from '../lean-check/unified-run.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-02-markup-01');
const check = process.argv.includes('--check');

/** @typedef {{ name: string, spec: string[], code: string, description: string, source: string }} Case */

/** The contexts of an error that stops the reading before the end of the source text. */
const CONTEXTS = {
	root: { before: '', after: '\n', where: 'at the component root' },
	element: { before: '<div>text ', after: '</div>\n', where: 'in an element' },
	block: { before: '{#if true}<b>x</b>', after: '{/if}\n', where: 'in a block' },
	after: { before: '<!-- c -->\n<br>{1}\n', after: '', where: 'after other markup' }
};

const EOF = 'markup.error.unexpected-eof';
const TOKEN = 'markup.error.expected-token';

/** Errors that do not depend on the context: [name, requirements, code, what, source]. */
const ANYWHERE = /** @type {Array<[string, string[], string, string, string]>} */ ([
	['start-tag-quote', [TOKEN], 'expected_token', 'a start tag that goes on with a quote instead of > or />', '<p ~"a">x</p>'],
	['start-tag-quote-void', [TOKEN], 'expected_token', 'a void element whose start tag goes on with a quote', "<br ~'>"],
	['end-tag-text', [TOKEN], 'expected_token', 'an end tag with text between its name and >', '<b>x</b ~y>'],
	['end-tag-attribute', [TOKEN], 'expected_token', 'an end tag with an attribute', '<b>x</b ~c="d">'],
	['brace-tag', [TOKEN], 'expected_token', 'an expression tag whose expression is followed by another token', '<i>{x ~y}</i>'],
	['brace-tag-space', [TOKEN], 'expected_token', 'an expression tag whose expression is followed by white space and another token', '<i>{ (x)\n ~y }</i>'],
	['brace-value', [TOKEN], 'expected_token', 'an attribute expression followed by another token', '<i a={x ~y}>z</i>'],
	['brace-value-quoted', [TOKEN], 'expected_token', 'a chunk of a quoted value whose expression is followed by another token', '<i a="b{x ~y}">z</i>'],
	['brace-spread', [TOKEN], 'expected_token', 'a spread attribute whose expression is followed by another token', '<i {...x ~y}>z</i>'],
	['brace-textarea', [TOKEN], 'expected_token', 'an expression in a textarea followed by another token', '<textarea>{x ~y}</textarea>'],
	['runs-on-tag', ['markup.error.expression-runs-on'], 'js_parse_error', 'an expression tag without }, whose expression goes on with the end tag', '<p>{x~</p>'],
	['runs-on-value', ['markup.error.expression-runs-on'], 'js_parse_error', 'an attribute expression without }, whose expression goes on with the end tag', '<i a={x~></i>'],
	['runs-on-call', ['markup.error.expression-runs-on'], 'js_parse_error', 'a call without }, whose expression goes on with the end tag', '<p>{f(1)~</p>'],
	['self-closing-division', ['markup.error.expression-runs-on'], 'expected_token', 'an attribute expression without } before />, where the / is read as a division operator', '<i a={x /~>'],
	['self-closing-division-directive', ['markup.error.expression-runs-on'], 'expected_token', 'a directive expression without } before />, where the / is read as a division operator', '<i onclick={f(1)} class:a={x.y /~>'],
	['self-closing-quoted', ['markup.error.expression-runs-on'], 'expected_token', 'a chunk of a quoted value without } before />, where the / is read as a division operator', '<i a="b{x /~>">'],
	['self-closing-regexp', ['markup.error.expression-runs-on'], 'expected_token', 'an attribute value { before />, which begins a regular expression literal that is not well-formed', '<p a={~/>x</p>'],
	['self-closing-spread', ['markup.error.expression-runs-on'], 'js_parse_error', 'a spread attribute without } before />', '<i {...x /~>'],
	['self-closing-tag', ['markup.error.expression-runs-on'], 'js_parse_error', 'an expression tag without } before the text />', '<i>{x /~></i>'],
	['self-closing-textarea', ['markup.error.expression-runs-on'], 'js_parse_error', 'an expression in a textarea without } before the text />', '<textarea>{x /~></textarea>'],
	['close-in-element', ['markup.error.block-close-in-element'], 'block_unexpected_close', 'a block close tag while an element of the block is open', '{#if true}<i>x{~/if}</i>'],
	['close-in-element-space', ['markup.error.block-close-in-element'], 'block_unexpected_close', 'a block close tag with white space while an element of the block is open', '{#each [1] as x}<i>{x}{~ /each}'],
	['close-in-nested', ['markup.error.block-close-in-element'], 'block_unexpected_close', 'a block close tag while a list item is open', '{#key 1}<ul><li>x{~/key}</li></ul>'],
	['else-in-element', ['markup.error.block-close-in-element'], 'block_invalid_continuation_placement', 'a block continuation while an element of the block is open', '{#if true}<i>x{~:else}y</i>{/if}'],
	['then-in-element', ['markup.error.block-close-in-element'], 'block_invalid_continuation_placement', 'a then clause while a paragraph is open', '{#await 1}<p>x{~:then y}z</p>{/await}'],
	['reserved-colon', ['markup.expression-tag.reserved-start', 'markup.error.block-close-in-element'], 'block_invalid_continuation_placement', 'a tag that begins with : after white space', '<i>{ ~:a}</i>'],
	['reserved-slash', ['markup.expression-tag.reserved-start', 'markup.error.block-close-in-element'], 'block_unexpected_close', 'a tag that begins with / and is no JavaScript comment', '<i>{~/a/g}</i>'],
	['empty-tag', ['markup.expression-tag.empty'], 'js_parse_error', 'an empty expression tag', '<i>{~}</i>'],
	['empty-tag-space', ['markup.expression-tag.empty'], 'js_parse_error', 'an expression tag that holds only white space', '<i>{ \n\t~}</i>'],
	['empty-tag-comment', ['markup.expression-tag.empty', 'markup.expression-tag.reserved-start'], 'js_parse_error', 'an expression tag that holds only a JavaScript comment', '<i>{~/* c */}</i>'],
	['empty-value', ['markup.expression-tag.empty'], 'js_parse_error', 'an empty attribute expression', '<i a={~}>x</i>'],
	['name-space', ['markup.name.invalid'], 'tag_invalid_name', 'a < followed by a space', '<~ p>'],
	['name-newline', ['markup.name.invalid'], 'tag_invalid_name', 'a < followed by a line feed', '<~\np>'],
	['name-nbsp', ['markup.name.invalid'], 'tag_invalid_name', 'a < followed by a no-break space', '<~\u00a0p>'],
	['name-gt', ['markup.name.invalid'], 'tag_invalid_name', 'a < followed by >', '<~>'],
	['void-end', ['markup.void.end-tag'], 'void_element_invalid_content', 'the end tag of a void element that is open', '<br>~</br>'],
	['void-end-alone', ['markup.void.end-tag'], 'void_element_invalid_content', 'an end tag that names a void element without a start tag', '~</input>'],
	['void-end-in-element', ['markup.void.end-tag'], 'void_element_invalid_content', 'an end tag that names a void element inside an element', '<i>x~</img ></i>'],
	['slash-space', ['markup.self-closing.space', TOKEN], 'expected_token', 'a start tag that ends in /, a space and >', '<i / ~>'],
	['slash-newline', ['markup.self-closing.space', TOKEN], 'expected_token', 'a start tag that ends in /, a line feed and >', '<i a="b" /\n~>'],
	['slash-space-void', ['markup.self-closing.space', TOKEN], 'expected_token', 'a void element whose start tag ends in /, a space and >', '<br / ~>'],
	['slash-attribute', [TOKEN], 'expected_token', 'a / before an attribute', '<i / ~a>x</i>'],
	['textarea-block', ['markup.textarea.block'], 'block_invalid_placement', 'a block in the content of a textarea', '<textarea>a{~#if x}b{/if}</textarea>'],
	['textarea-tag', ['markup.textarea.block'], 'tag_invalid_placement', 'a special tag in the content of a textarea', '<textarea>{~@html x}</textarea>'],
	['textarea-block-second', ['markup.textarea.block'], 'block_invalid_placement', 'a block after an expression in the content of a textarea', '<textarea>{1}{~#key x}{/key}</textarea>'],
	['quote-double', ['attr.syntax.quote-without-equals', TOKEN], 'expected_token', 'an attribute name followed by "', '<i a~"b">x</i>'],
	['quote-single', ['attr.syntax.quote-without-equals', TOKEN], 'expected_token', "an attribute name followed by white space and '", "<i a ~'b'>x</i>"],
	['quote-newline', ['attr.syntax.quote-without-equals', TOKEN], 'expected_token', 'an attribute name followed by a line feed and "', '<i a b\n~"c">x</i>'],
	['shorthand-empty', ['attr.syntax.shorthand-invalid'], 'attribute_empty_shorthand', '{} in a start tag', '<i {~}>x</i>'],
	['shorthand-space', ['attr.syntax.shorthand-invalid'], 'attribute_empty_shorthand', 'braces around white space in a start tag', '<i {  ~}>x</i>'],
	['shorthand-digit', ['attr.syntax.shorthand-invalid'], 'attribute_empty_shorthand', 'a number in braces in a start tag', '<i {~1}>x</i>'],
	['shorthand-string', ['attr.syntax.shorthand-invalid'], 'attribute_empty_shorthand', 'a string in braces in a start tag', "<i { ~'a'}>x</i>"],
	['shorthand-reserved', ['attr.syntax.shorthand-invalid'], 'unexpected_reserved_word', 'a reserved word as a shorthand', '<i {~if}>x</i>'],
	['shorthand-reserved-space', ['attr.syntax.shorthand-invalid'], 'unexpected_reserved_word', 'a reserved word between white space as a shorthand', '<i { ~class }>x</i>'],
	['shorthand-member', ['attr.syntax.shorthand-invalid', TOKEN], 'expected_token', 'a member expression as a shorthand', '<i {a~.b}>x</i>'],
	['shorthand-open', ['attr.syntax.shorthand-invalid', TOKEN], 'expected_token', 'a shorthand without }', '<i {a~>x</i>'],
	['shorthand-two', ['attr.syntax.shorthand-invalid', TOKEN], 'expected_token', 'two identifiers in a shorthand', '<i {a ~b}>x</i>'],
	['value-gt', ['attr.value.empty-unquoted'], 'expected_attribute_value', '= followed by >', '<i a=~>x</i>'],
	['value-space-gt', ['attr.value.empty-unquoted'], 'expected_attribute_value', '= followed by white space and >', '<i a= \n~>x</i>'],
	['value-self-closing', ['attr.value.empty-unquoted'], 'expected_attribute_value', 'a second attribute with = followed by >', '<i a="b" c=~>x</i>'],
	['value-equals', ['attr.value.empty-unquoted'], 'expected_attribute_value', '= followed by =', '<i a=~=b>x</i>'],
	['value-lt', ['attr.value.empty-unquoted'], 'expected_attribute_value', '= followed by <', '<i a=~<b>x</i>'],
	['value-backtick', ['attr.value.empty-unquoted'], 'expected_attribute_value', '= followed by a backtick', '<i a=~`b`>x</i>'],
	['value-block', ['attr.value.block'], 'block_invalid_placement', 'a block as an unquoted attribute value', '<i a={~#if x}b{/if}>x</i>'],
	['value-block-quoted', ['attr.value.block'], 'block_invalid_placement', 'a block in a quoted attribute value after text', '<i a="b {~#if x}c{/if}">x</i>'],
	['value-tag', ['attr.value.block'], 'tag_invalid_placement', 'a special tag as an unquoted attribute value', '<i a={~@html x}>x</i>'],
	['value-tag-quoted', ['attr.value.block'], 'tag_invalid_placement', 'a special tag in a single-quoted attribute value after an expression', "<i a='{1}{~@html x}'>x</i>"]
]);

/** Errors at the end of the source text, and errors that depend on what is around them. */
const WHOLE = /** @type {Array<[string, string[], string, string, string]>} */ ([
	['eof-lt', [EOF], 'unexpected_eof', 'the source text ends after <', 'a<~'],
	['eof-lt-element', [EOF], 'unexpected_eof', 'the source text ends after < in an element', '<div>a<~'],
	['eof-end-tag-start', [EOF], 'unexpected_eof', 'the source text ends after </', 'a</~'],
	['eof-end-tag-start-element', [EOF], 'unexpected_eof', 'the source text ends after </ in an element', '<div>a</~'],
	['eof-end-tag-start-space', [EOF], 'unexpected_eof', 'the source text ends after </ and white space', '<div>a</ \n~'],
	['eof-attach', ['attach.whitespace'], 'expected_whitespace', 'the source text ends after {@attach, where white space is required', '<div {@attach~'],
	['eof-value-brace', [TOKEN], 'expected_token', 'the source text ends after a complete expression in an attribute value', '<div a={x~'],
	['eof-value-quoted-brace', [TOKEN], 'expected_token', 'the source text ends after a complete expression in a quoted attribute value', '<div a="b{x~'],
	['eof-shorthand', [TOKEN, 'attr.syntax.shorthand-invalid'], 'expected_token', 'the source text ends after the identifier of a shorthand', '<div {a~'],
	['eof-spread', [TOKEN], 'expected_token', 'the source text ends after the expression of a spread attribute', '<div {...x~'],
	['eof-textarea-brace', [TOKEN], 'expected_token', 'the source text ends after an expression in a textarea', '<textarea>a{x~'],
	['eof-value-no-expression', ['markup.expression-tag.empty'], 'js_parse_error', 'the source text ends where the expression of an attribute value is required', '<div a={~'],
	['eof-shorthand-empty', ['attr.syntax.shorthand-invalid'], 'attribute_empty_shorthand', 'the source text ends after a { in a start tag', '<div {~'],
	['eof-slash', [TOKEN], 'expected_token', 'the source text ends after the / of a start tag', '<br/~'],
	['eof-comment-start', [EOF, 'markup.comment.unterminated'], 'unexpected_eof', 'the source text ends after <!--', '<p>a</p><!--~'],
	['eof-comment-start-element', [EOF, 'markup.comment.unterminated'], 'unexpected_eof', 'the source text ends after <!-- in an element', '<p>a<!--~'],
	['eof-name', [EOF], 'unexpected_eof', 'the source text ends after a tag name', '<div~'],
	['eof-start-tag-space', [EOF], 'unexpected_eof', 'the source text ends after white space in a start tag', '<div \n~'],
	['eof-attribute', [EOF], 'unexpected_eof', 'the source text ends after an attribute', '<div a="b" c~'],
	['eof-component-tag', [EOF], 'unexpected_eof', 'the source text ends in the start tag of a component', '<Foo a~'],
	['eof-equals', [EOF, 'attr.value.eof'], 'unexpected_eof', 'the source text ends after = in a start tag', '<div a=~'],
	['eof-value', [EOF, 'attr.value.eof'], 'unexpected_eof', 'the source text ends in an unquoted value', '<div a=b~'],
	['eof-value-double', [EOF, 'attr.value.eof'], 'unexpected_eof', 'the source text ends in a double-quoted value', '<div a="b c>d</div>~'],
	['eof-value-single', [EOF, 'attr.value.eof'], 'unexpected_eof', 'the source text ends in a single-quoted value', "<div a='~"],
	['eof-value-chunk', [EOF, 'attr.value.eof'], 'unexpected_eof', 'the source text ends in a quoted value after an expression', '<div a="{1} ~'],
	['eof-textarea', [EOF, 'markup.textarea.eof'], 'unexpected_eof', 'the source text ends in the content of a textarea', '<textarea>a~'],
	['eof-textarea-empty', [EOF, 'markup.textarea.eof'], 'unexpected_eof', 'the source text ends at the beginning of the content of a textarea', '<textarea>~'],
	['eof-textarea-expression', [EOF, 'markup.textarea.eof'], 'unexpected_eof', 'the source text ends after an expression in a textarea', '<div><textarea>a{1}b</div>~'],
	['eof-textarea-other-end', ['markup.textarea.eof'], 'unexpected_eof', 'the content of a textarea is followed by another end tag', '<textarea>a</textare>~'],
	['comment-open', ['markup.comment.unterminated', TOKEN], 'expected_token', 'a comment without -->', '<p>a</p><!-- b~'],
	['comment-open-markup', ['markup.comment.unterminated', TOKEN], 'expected_token', 'a comment without --> followed by markup', '<!-- a <p>b</p>~'],
	['comment-short', ['markup.comment.unterminated', TOKEN], 'expected_token', '<!--> is not a complete comment', '<!-->~'],
	['comment-short-dash', ['markup.comment.unterminated', TOKEN], 'expected_token', '<!---> is not a complete comment', '<!--->~'],
	['comment-short-element', ['markup.comment.unterminated', TOKEN], 'expected_token', '<!--> in an element is not a complete comment', '<p><!--></p>~'],
	['comment-end-tag', ['markup.comment.unterminated', TOKEN], 'expected_token', '<!-- does not begin an element: an end tag that repeats it does not close it', '<!--a></!--a>~'],
	['raw-script', ['markup.raw-text.unterminated', TOKEN], 'expected_token', 'a nested script element without an end tag', '<div><script>let a = 1;</div>~'],
	['raw-style', ['markup.raw-text.unterminated', TOKEN], 'expected_token', 'a nested style element without an end tag', '<div><style>p { color: red }</div>~'],
	['raw-block', ['markup.raw-text.unterminated', TOKEN], 'expected_token', 'a script element in a block without an end tag', '{#if true}<script>a{/if}~'],
	['raw-case', ['markup.raw-text.unterminated', TOKEN], 'expected_token', 'a nested script element whose end tag has another case', '<div><script>a</SCRIPT></div>~'],
	['raw-space', ['markup.raw-text.unterminated', TOKEN], 'expected_token', 'a nested script element whose end tag has white space', '<div><script>a</script ></div>~'],
	['eof-end-tag', [TOKEN], 'expected_token', 'the source text ends after the name of an end tag', '<b>x</b~'],
	['eof-brace', [TOKEN], 'expected_token', 'the source text ends after the expression of an expression tag', '{x~'],
	['unclosed', ['markup.error.element-unclosed', 'html.autoclose.unclosed'], 'element_unclosed', 'an element without an end tag', '<div>a~'],
	['unclosed-nested', ['markup.error.element-unclosed', 'html.autoclose.unclosed'], 'element_unclosed', 'an element with an end tag inside one without', '<div><b>a</b>~'],
	['unclosed-p', ['html.autoclose.unclosed'], 'element_unclosed', 'a p element is not closed by the end of the source text', '<p>a~'],
	['unclosed-li', ['html.autoclose.unclosed'], 'element_unclosed', 'an li element is not closed by the end of the source text', '<ul><li>a<li>b~'],
	['unclosed-in-block', ['markup.error.element-unclosed', 'html.autoclose.unclosed'], 'element_unclosed', 'an element in a block that is also open', '{#if true}<i>a~'],
	['unclosed-in-component', ['markup.error.element-unclosed', 'html.autoclose.unclosed'], 'element_unclosed', 'an element in a component that is also open', '<Foo><i>a~'],
	['unclosed-block', ['markup.error.element-unclosed'], 'block_unclosed', 'a block in an element, both open', '<div>{#if true}a~'],
	['unclosed-component', ['markup.error.element-unclosed'], 'block_unclosed', 'a component in an element, both open', '<div><Foo>a~'],
	['end-root', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag without an element, at the component root', 'a~</div>'],
	['end-other', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag that names no open element reaches the component root', '<div><i>a~</b></i></div>'],
	['end-block', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag reaches a block', '<div>{#if true}a~</div>{/if}'],
	['end-block-element', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag closes an element of a block and reaches the block', '<div>{#if true}<i>a~</div>{/if}'],
	['end-component', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag reaches a component', '<div><Foo>a~</div></Foo>'],
	['end-special', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag reaches a special element', '<div><svelte:element this="i">a~</div></svelte:element>'],
	['end-twice', ['html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'a second end tag of the same element', '<b>a</b>~</b>'],
	['autoclosed-p', ['html.autoclose.end-tag-error-autoclosed'], 'element_invalid_closing_tag_autoclosed', 'the end tag of a p that a div closed', '<p>a<div>b</div>~</p>'],
	['autoclosed-li', ['html.autoclose.end-tag-error-autoclosed'], 'element_invalid_closing_tag_autoclosed', 'the end tag of a dt that a dd closed', '<dl><dt>a<dd>b</dd>~</dt></dl>'],
	['autoclosed-block', ['html.autoclose.end-tag-error-autoclosed'], 'element_invalid_closing_tag_autoclosed', 'the end of a block is not an end tag', '{#if true}<p><div></div>{/if}~</p>'],
	['autoclosed-in-element', ['html.autoclose.end-tag-error-autoclosed'], 'element_invalid_closing_tag_autoclosed', 'elements closed after the p was closed do not close its parent', '<main><p>a<div><b>c</b></div>~</p></main>'],
	['autoclosed-parent', ['html.autoclose.end-tag-error-autoclosed', 'html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag has closed the parent of the p that a div closed', '<main><p>a<div>b</div></main>~</p>'],
	['autoclosed-other', ['html.autoclose.end-tag-error-autoclosed', 'html.autoclose.end-tag-error'], 'element_invalid_closing_tag', 'an end tag that names another element than the one a start tag closed', '<p>a<div>b</div>~</i>']
]);

/** @type {Case[]} */
const CASES = [
	...ANYWHERE.flatMap(([name, spec, code, what, source]) =>
		Object.entries(CONTEXTS).map(([context, c]) => ({
			name: `${name}-${context}`,
			spec,
			code,
			description: `${what[0].toUpperCase()}${what.slice(1)}, ${c.where}: ${code}`,
			source: c.before + source.replace('~', '') + c.after
		}))
	),
	...WHOLE.map(([name, spec, code, what, source]) => ({
		name,
		spec,
		code,
		description: `${what[0].toUpperCase()}${what.slice(1)}: ${code}`,
		source: source.replace('~', '')
	}))
];

/** @type {Array<string | null>} */
const codes = JSON.parse(
	execFileSync(BIN, ['syntax-code'], {
		input: JSON.stringify({ items: CASES.map((c) => ({ ...astItem(c.source), selfClosing: selfClosing(c.source) })) }),
		encoding: 'utf8',
		maxBuffer: 1 << 26
	})
);

const header = `// Generated by tools/lean-packages/02-markup-01.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg02Markup01.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
/** @type {string[]} */
const wrong = [];
for (const [i, c] of CASES.entries()) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases ${c.name}`);
	if (codes[i] !== c.code) wrong.push(`${c.name}: ${JSON.stringify(c.source)}: the model gives ${codes[i]}, the requirements ${c.code}`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: ${JSON.stringify(codes[i])} }
});
`
	);
}
if (wrong.length) throw new Error(wrong.join('\n'));

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, text] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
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
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
