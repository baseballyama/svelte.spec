import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.output.external"],
	description: "With css: \"external\" the component adds no style element and the server head does not contain the style sheet",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		// the harness inserts the returned CSS in one style element
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		// comments and hydration markers in the head are implementation-defined; only the absence of the style sheet is checked
		assert.equal((head.match(/<style\b/g) ?? []).length, 0);
		assert.ok(!head.includes('color'));
	}
});
