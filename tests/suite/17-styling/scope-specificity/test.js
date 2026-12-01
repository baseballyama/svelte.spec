import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.specificity"],
	description: "A scoped selector gains (0,1,0) of specificity exactly once",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.one')), 'rgb(0, 128, 0)');
		assert.equal(color(target.querySelector('.two')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.three')), 'rgb(0, 128, 0)');
	}
});
