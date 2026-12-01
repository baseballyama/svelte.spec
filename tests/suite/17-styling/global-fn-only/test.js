import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn"],
	description: "A selector that is only :global(...) applies to any element of the document",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.child')), 'rgb(255, 0, 0)');
	}
});
