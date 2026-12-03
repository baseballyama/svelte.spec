import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

/**
 * @param {import('node:assert/strict')} assert
 * @param {ParentNode} root
 * @param {(el: Element) => CSSStyleDeclaration} cs
 */
function check(assert, root, cs) {
	const [a, b, c] = root.querySelectorAll('div');
	// the later of the spread and the static class attribute wins, and the element keeps the scope
	assert.ok(a.classList.contains('foo') && !a.classList.contains('bar'));
	assert.ok(b.classList.contains('qux') && !b.classList.contains('foo'));
	assert.ok(c.classList.contains('bar'));
	for (const el of [a, b, c]) assert.equal(cs(el).color, 'rgb(255, 0, 0)');
	assert.notEqual(cs(a).fontWeight, '700');
	assert.equal(cs(c).fontWeight, '700');
}

export default defineTest({
	spec: ['css.analysis.spread', 'css.scope.own-elements'],
	description: 'Elements with a spread attribute before or after a static class attribute bear the scope, in legacy mode (ported from the reference test runtime-legacy/spread-element-scope)',
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected', runes: false },

	test({ target, assert, window }) {
		check(assert, target, (el) => window.getComputedStyle(el));
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => check(assert, root, cs));
	}
});
