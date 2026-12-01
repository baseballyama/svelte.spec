import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.only-own-elements"],
	description: "A scoped rule of a child component does not apply to the elements of its parent",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(0, 0, 0)');
		assert.equal(color(target.querySelector('.child')), 'rgb(255, 0, 0)');
	}
});
