import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn-list"],
	description: "A lone :global(...) with several selectors matches each of them",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.child')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.other')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.none')), 'rgb(0, 0, 0)');
	}
});
