import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.where"],
	description: ":where(...) keeps zero specificity in a scoped style sheet",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('p')), 'rgb(0, 128, 0)');
	}
});
