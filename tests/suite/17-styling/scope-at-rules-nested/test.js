import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

/**
 * @param {import('node:assert/strict')} assert
 * @param {ParentNode} root
 * @param {(el: Element) => CSSStyleDeclaration} cs
 */
function check(assert, root, cs) {
	const q = (/** @type {string} */ s) => /** @type {Element} */ (root.querySelector(s));
	// a declaration directly in the nested @media applies to the parent rule's elements
	assert.equal(cs(q('div')).backgroundColor, 'rgb(0, 0, 255)');
	// the nested rules are descendants of the parent rule's elements, and are scoped
	assert.equal(cs(q('div > .plain')).color, 'rgb(255, 0, 0)');
	assert.equal(cs(q('div > b')).color, 'rgb(255, 0, 0)');
	assert.notEqual(cs(q('.child')).color, 'rgb(255, 0, 0)');
	assert.notEqual(cs(q('span.outside')).color, 'rgb(255, 0, 0)');
	assert.notEqual(cs(q('b.outside')).color, 'rgb(255, 0, 0)');
	// no second (0,1,0) for the nested rule: :global(div span.k) (0,1,2) comes later and wins
	assert.equal(cs(q('.k')).color, 'rgb(0, 128, 0)');
}

export default defineTest({
	spec: ['css.scope.at-rules', 'css.scope.specificity-nested', 'css.nesting.implicit', 'css.nesting.scope'],
	description: 'A conditional at-rule nested in a style rule: its declarations apply to the parent rule\'s elements, its rules are nested in the parent rule (through the at-rule) and scoped, and they gain no second (0,1,0)',
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window }) {
		check(assert, target, (el) => window.getComputedStyle(el));
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => check(assert, root, cs));
	}
});
