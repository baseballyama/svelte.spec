import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.element"],
	description: "A nested style element can be matched by the component style sheet",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(window.getComputedStyle(target.querySelector('style')).display, 'block');
	}
});
