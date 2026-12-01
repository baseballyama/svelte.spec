import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.unused"],
	description: "An unused selector never applies, even to a scoped element that later gets the class",
	kind: 'runtime',
	warnings: ["css_unused_selector"],

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const span = target.querySelector('span');
		span.classList.add('y');
		assert.equal(color(span), 'rgb(0, 0, 0)');
	}
});
