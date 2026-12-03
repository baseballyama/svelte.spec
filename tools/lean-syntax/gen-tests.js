#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-syntax) from the Lean model of the syntax
 * (formal/lean/SvelteSyntax, Annex D.4, the `ast` command): the expected code of each syntax
 * error is the code that the model gives (SvelteSyntax/Errors.lean), and the expected HTML of each
 * accepted component is the static rendering of the abstract syntax that the model constructs
 * after preprocessing (SvelteSyntax/Preprocess.lean, SvelteSyntax/Build.lean).
 *
 *   node tools/lean-syntax/gen-tests.js [--check]
 *
 * With --check, nothing is written; the script fails if a generated file would change.
 * The answers of the external nonterminals come from the JavaScript oracle (front.js).
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst } from './front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-syntax');
const check = process.argv.includes('--check');

/**
 * Each case: a name, the requirements it tests, a description, and the source text of
 * main.svelte. `html` cases are accepted components whose content is static; `error` cases are
 * rejected with a syntax error.
 * @type {{ name: string, spec: string[], description: string, source: string, kind: 'html' | 'error' }[]}
 */
const CASES = [
	// PreprocessComponentSource (sec-preprocesscomponentsource)
	{ name: 'bom-leading', kind: 'html', spec: ['source.bom.leading'], description: 'a leading U+FEFF is not part of the component', source: '﻿<p>a</p>' },
	{ name: 'bom-inside-text', kind: 'html', spec: ['source.bom.not-elsewhere'], description: 'a U+FEFF that is not the first code point is kept', source: '<p>a﻿b</p>' },
	{ name: 'bom-twice', kind: 'html', spec: ['source.bom.leading', 'source.bom.not-elsewhere'], description: 'of two leading U+FEFF, only the first is removed; the second is a text node of the template', source: '﻿﻿<p>a</p>' },
	{ name: 'trailing-nbsp', kind: 'html', spec: ['source.trailing-whitespace'], description: 'trailing U+00A0 and U+3000 are removed with the other trailing white space', source: '<p>a</p> 　\n' },
	{ name: 'trailing-whitespace-script-eof', kind: 'error', spec: ['source.trailing-whitespace', 'source.script.eof'], description: 'trailing white space, here U+00A0 and a line feed, is removed before the grammar is matched, so the source text ends immediately after the start tag of a top-level script element', source: '<script>\n \n' },
	// raw text (sec-raw-text-elements)
	{ name: 'raw-text-unterminated', kind: 'error', spec: ['markup.raw-text.unterminated'], description: 'a nested style element without its end tag', source: '<div><style>p {}</div>' },
	// syntax error codes of chapter 02 (sec-fragments-syntax-errors)
	{ name: 'eof-element', kind: 'error', spec: ['markup.error.element-unclosed'], description: 'the source text ends inside the content of a regular element', source: '<div><span></span>' },
	{ name: 'eof-attribute-value', kind: 'error', spec: ['markup.error.unexpected-eof'], description: 'the source text ends inside a quoted attribute value', source: '<div class="a' },
	{ name: 'eof-after-lt', kind: 'error', spec: ['markup.error.unexpected-eof'], description: 'the source text ends immediately after <', source: '<p>a</p><' },
	{ name: 'eof-comment', kind: 'error', spec: ['markup.error.expected-token'], description: 'a comment without -->', source: '<p>a</p><!-- a' },
	{ name: 'expression-tag-extra-token', kind: 'error', spec: ['markup.error.expected-token'], description: 'an expression tag whose expression is followed by another token', source: '<p>{1 2}</p>' },
	{ name: 'block-close-in-element', kind: 'error', spec: ['markup.error.block-close-in-element', 'block.close-unexpected'], description: 'a block close tag does not close an open regular element', source: '{#if true}<div>{/if}</div>' },
	{ name: 'continuation-in-element', kind: 'error', spec: ['markup.error.block-close-in-element', 'block.continuation-placement'], description: 'a block continuation does not close an open regular element', source: '{#if true}<div>{:else}</div>{/if}' },
	{ name: 'tag-name-empty', kind: 'error', spec: ['markup.name.invalid'], description: '< followed by white space in text', source: '<div>x < y</div>' },
	{ name: 'void-end-tag', kind: 'error', spec: ['markup.void.end-tag'], description: 'an end tag that names a void element', source: '<div></hr></div>' },
	{ name: 'end-tag-in-block', kind: 'error', spec: ['html.autoclose.end-tag-error'], description: 'an end tag that reaches a block before it matches an element', source: '<i>{#if true}<b>x</i>{/if}</i>' },
	{ name: 'component-end-tag', kind: 'error', spec: ['component.syntax.end-tag'], description: 'the end tag of a component element names another element', source: '<Foo></Bar>' },
	// attributes (sec-attributes-syntax)
	{ name: 'shorthand-string', kind: 'error', spec: ['attr.syntax.shorthand-invalid'], description: 'an attribute shorthand whose content is not an identifier', source: '<div {"a"}></div>' },
	{ name: 'value-missing', kind: 'error', spec: ['attr.value.empty-unquoted'], description: '= followed by white space and >', source: '<input value= >' },
	{ name: 'static-attribute-value-missing', kind: 'error', spec: ['source.static-attribute.missing-value'], description: 'a static attribute of a style element with = and no value', source: '<style media=></style>' },
	{ name: 'block-in-attribute', kind: 'error', spec: ['block.invalid-placement', 'attr.value.block'], description: 'a block in a quoted attribute value', source: '<div title="{#if true}a{/if}"></div>' },
	{ name: 'special-tag-in-textarea', kind: 'error', spec: ['markup.textarea.block'], description: 'a special tag in the content of a textarea', source: '<textarea>{@html "a"}</textarea>' },
	// blocks (sec-blocks-syntax-errors)
	{ name: 'block-unknown-type', kind: 'error', spec: ['block.unknown-type'], description: 'a block keyword that is not defined', source: '{#for x}{/for}' },
	{ name: 'block-eof-after-hash', kind: 'error', spec: ['block.eof-in-tag', 'block.unknown-type'], description: 'the source text ends after {#', source: '<p>a</p>{#' },
	{ name: 'block-unclosed', kind: 'error', spec: ['block.unclosed'], description: 'the source text ends inside the content of a block', source: '{#if true}<p>x</p>' },
	{ name: 'block-unclosed-in-element', kind: 'error', spec: ['block.unclosed', 'markup.error.element-unclosed'], description: 'a block is the innermost open construct, inside a regular element', source: '<div>{#key 1}<p>x</p>' },
	{ name: 'continuation-in-key', kind: 'error', spec: ['block.continuation-placement'], description: 'a continuation tag in a key block', source: '{#key 1}a{:else}b{/key}' },
	{ name: 'continuation-at-root', kind: 'error', spec: ['block.continuation-placement'], description: 'a continuation tag at the component root', source: '<p>a</p>{:then}' },
	{ name: 'close-at-root', kind: 'error', spec: ['block.close-unexpected'], description: 'a closing tag at the component root', source: '<p>a</p>{/each}' },
	{ name: 'close-mismatch', kind: 'error', spec: ['block.close-mismatch'], description: 'a closing tag that names another block', source: '{#if true}a{/each}' },
	{ name: 'if-else-duplicate', kind: 'error', spec: ['if.else-duplicate'], description: 'an else if continuation after the else clause', source: '{#if true}a{:else}b{:else if false}c{/if}' },
	{ name: 'each-else-duplicate', kind: 'error', spec: ['each.else-duplicate'], description: 'a second else clause of an each block', source: '{#each [] as x}{x}{:else}a{:else}b{/each}' },
	{ name: 'await-then-duplicate', kind: 'error', spec: ['await.clause-duplicate'], description: 'a then clause after a then given in the opening tag', source: '{#await Promise.resolve(1) then v}{v}{:then w}{w}{/await}' },
	{ name: 'await-catch-duplicate', kind: 'error', spec: ['await.clause-duplicate'], description: 'a second catch clause', source: '{#await Promise.resolve(1)}a{:catch e}b{:catch f}c{/await}' },
	// special tags
	{ name: 'special-unknown', kind: 'error', spec: ['render.special.unknown-tag'], description: '{@ followed by a name that is not a tag name', source: '{@htm "a"}' },
	{ name: 'attach-in-fragment', kind: 'error', spec: ['attach.fragment', 'render.special.unknown-tag'], description: 'an attach tag as a node of a fragment', source: '<div></div>{@attach () => {}}' },
	{ name: 'declaration-interface', kind: 'error', spec: ['decl.invalid-type'], description: 'a tag whose content starts with the word interface', source: '{interface I {}}' },
	// identifiers and white space (sec-identifier-syntax-errors, sec-grammar-notation-syntax-errors)
	{ name: 'each-index-reserved', kind: 'error', spec: ['notation.identifier.error-reserved'], description: 'a template reserved word as the index of an each block', source: '{#each [1] as x, default}{x}{/each}' },
	{ name: 'each-index-digit', kind: 'error', spec: ['notation.identifier.error-expected'], description: 'an index of an each block that starts with a digit', source: '{#each [1] as x, 2}{x}{/each}' },
	{ name: 'each-no-whitespace', kind: 'error', spec: ['notation.syntax-error.expected-whitespace'], description: 'no white space between #each and its expression', source: '{#each[1] as x}{x}{/each}' },
	// continuation tags of an if block (sec-if-block-syntax-errors)
	{ name: 'if-continuation-elsewhere', kind: 'error', spec: ['if.continuation-invalid'], description: 'else followed by letters in a continuation tag of an if block', source: '{#if true}a{:elsewhere}b{/if}' },
	{ name: 'if-elseif-spelling', kind: 'error', spec: ['if.elseif-spelling'], description: 'else immediately followed by if in a continuation tag', source: '{#if true}a{:elseif false}b{/if}' },
	// declaration tags (sec-declaration-tag-early-errors)
	{ name: 'declaration-var-nbsp', kind: 'error', spec: ['decl.invalid-type'], description: 'the word var followed by U+00A0, which is not an IdentifierPart', source: '{var\u00a0x = 1}' },
	// the codes of the external nonterminals (sec-externalpattern, sec-externalsnippetparameters)
	{ name: 'pattern-expected', kind: 'error', spec: ['notation.external.pattern.error-expected'], description: 'an each block context that starts with a digit', source: '{#each [] as 1}{/each}' },
	{ name: 'pattern-bracket-mismatch', kind: 'error', spec: ['notation.external.pattern.error-bracket'], description: 'an array pattern closed by }', source: '{#each [] as [a}{/each}' },
	{ name: 'pattern-unterminated-string', kind: 'error', spec: ['notation.external.bracket-matching.unterminated-string'], description: 'a string literal in a pattern that is not closed', source: '{#each [] as {a = "x}{/each}' },
	{ name: 'snippet-parameters-unclosed', kind: 'error', spec: ['notation.external.snippet-parameters.no-strings'], description: 'a ( inside a string literal of the parameters is counted, so the list is not closed', source: '{#snippet f(a = "(")}{/snippet}' },
	// top-level script and style
	{ name: 'script-unclosed', kind: 'error', spec: ['source.script.unclosed'], description: 'a top-level script element without an end tag', source: '<p>a</p>\n<script>\n\tlet a = 1;\n' },
	{ name: 'css-expected-identifier', kind: 'error', spec: ['css.syntax.expected-identifier'], description: 'a class selector without a name', source: '<p>a</p>\n<style>\n\t. { color: red; }\n</style>' },
	{ name: 'css-trailing-combinator', kind: 'error', spec: ['css.syntax.trailing-combinator'], description: 'a combinator followed by the block', source: '<p>a</p>\n<style>\n\tp > { color: red; }\n</style>' },
	{ name: 'css-empty-declaration', kind: 'error', spec: ['css.syntax.empty-declaration'], description: 'a declaration whose value is only white space and a comment', source: '<p>a</p>\n<style>\n\tp { color: /* x */ ; }\n</style>' },
	{ name: 'css-eof-value', kind: 'error', spec: ['css.syntax.unexpected-eof'], description: 'the source text ends inside the value of a declaration', source: '<p>a</p>\n<style>\n\tp { color: red' },
	{ name: 'css-eof-block', kind: 'error', spec: ['css.syntax.expected-token-eof'], description: 'the source text ends where the } of a block is expected', source: '<p>a</p>\n<style>\n\tp { color: red;' }
];

/** Escape for an HTML text node. */
const escText = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
/** Escape for a double-quoted attribute value. */
const escAttr = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;');

/**
 * The HTML of a fragment of the abstract syntax, for the static subset: text nodes and regular
 * elements whose attributes are text only.
 * @param {any[]} nodes
 * @returns {string}
 */
function render(nodes) {
	return nodes
		.map((n) => {
			if (n.text) return escText(n.text.t.data);
			if (n.element && n.element.e.form === 'regular') {
				const e = n.element.e;
				const attrs = e.attributes.map((a) => {
					if (!a.attribute) throw new Error('not static: ' + JSON.stringify(a));
					const v = a.attribute.a.value;
					if (v === 'true' || v?.true !== undefined || v === null) return ` ${a.attribute.a.name}`;
					const chunks = v.chunks?.chunks ?? [];
					if (!chunks.every((c) => c.text)) throw new Error('not static: ' + JSON.stringify(a));
					return ` ${a.attribute.a.name}="${escAttr(chunks.map((c) => c.text.data).join(''))}"`;
				});
				const VOID = ['area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'source', 'track', 'wbr'];
				if (VOID.includes(e.name)) return `<${e.name}${attrs.join('')}>`;
				return `<${e.name}${attrs.join('')}>${render(e.children)}</${e.name}>`;
			}
			throw new Error('not static: ' + JSON.stringify(n).slice(0, 200));
		})
		.join('');
}

/**
 * The text content of a fragment of the abstract syntax, for the static subset of `render`: the
 * data of its text nodes in document order.
 * @param {any[]} nodes
 * @returns {string}
 */
function textContent(nodes) {
	return nodes.map((n) => (n.text ? n.text.t.data : textContent(n.element.e.children))).join('');
}

const header = `// Generated by tools/lean-syntax/gen-tests.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Annex D.4, \`ast\`). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

const outs = await runAst(CASES.map((c) => astItem(c.source)));
let changed = 0;
const names = new Set();
for (const [i, c] of CASES.entries()) {
	const o = outs[i];
	if (names.has(c.name)) throw new Error(`duplicate name ${c.name}`);
	names.add(c.name);
	let body;
	if (c.kind === 'error') {
		if (o.ok) throw new Error(`${c.name}: the model accepts the source text`);
		body = `export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ' (generated from the Lean model)')},
	kind: 'compile-error',
	error: { code: ${JSON.stringify(o.error.code)} }
});
`;
	} else {
		if (!o.ok) throw new Error(`${c.name}: the model rejects the source text with ${o.error.code}`);
		const html = render(o.component.fragment);
		// the harness compares `html` after collapsing white space, which includes U+FEFF, U+00A0
		// and U+3000 (JavaScript `\s`): the text content is compared exactly as well
		const text = JSON.stringify(textContent(o.component.fragment)).replace(/[\u0080-\uffff]/g, (ch) => `\\u${ch.charCodeAt(0).toString(16).padStart(4, '0')}`);
		body = `export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description + ' (generated from the Lean model)')},
	kind: 'runtime',
	html: ${JSON.stringify(html)},
	test({ target, assert }) {
		assert.equal(target.textContent, ${text});
	},
	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		assert.equal(template.content.textContent, ${text});
	}
});
`;
	}
	const dir = path.join(OUT, c.name);
	const files = { 'main.svelte': c.source, 'test.js': header + '\n' + body };
	for (const [f, text] of Object.entries(files)) {
		const p = path.join(dir, f);
		const old = fs.existsSync(p) ? fs.readFileSync(p, 'utf8') : null;
		if (old === text) continue;
		changed++;
		if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
		else {
			fs.mkdirSync(dir, { recursive: true });
			fs.writeFileSync(p, text);
		}
	}
}
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
