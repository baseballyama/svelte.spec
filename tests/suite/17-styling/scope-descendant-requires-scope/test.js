import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.descendant"],
	description: "Every scoped part of a complex selector must match an element of the component",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.passed')), 'rgb(0, 128, 0)');
	}
});
