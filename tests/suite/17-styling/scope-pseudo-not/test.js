import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.not","css.scope.only-own-elements"],
	description: ":not(...) arguments are not scoped, the subject is",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.a')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.k')), 'rgb(0, 0, 0)');
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 0)');
	}
});
