import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.only-own-elements","css.analysis.child-component"],
	description: "A scoped rule does not apply to the elements of a child component",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 0)');
	}
});
