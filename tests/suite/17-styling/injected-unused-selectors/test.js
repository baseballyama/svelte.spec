import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.client","css.injected.server","css.scope.unused"],
	description: "An injected style sheet with unused selectors, including in lists and around comments containing commas, applies its used selectors (ported from the reference tests server-side-rendering/css-injected-options-minify and css-injected-unused-selector-comma-in-comment)",
	kind: 'runtime',
	warnings: ['css_unused_selector', 'css_unused_selector', 'css_unused_selector', 'css_unused_selector', 'css_unused_selector', 'css_unused_selector', 'css_unused_selector'],

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = window.getComputedStyle(/** @type {Element} */ (target.querySelector('.foo')));
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(cs.color, 'rgb(0, 128, 0)');
		assert.equal(cs.backgroundColor, 'rgb(0, 128, 0)');
		assert.equal(cs.fontWeight, '700');
		assert.equal(cs.fontStyle, 'italic');
	},

	testServer({ html, head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
