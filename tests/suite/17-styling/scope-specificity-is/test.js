import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.specificity-is"],
	description: "Scope requirements inside :is(...) are counted once",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.one')), 'rgb(0, 128, 0)');
		assert.equal(color(target.querySelector('.two')), 'rgb(0, 128, 0)');
		assert.equal(color(target.querySelector('.three')), 'rgb(255, 0, 0)');
	}
});
