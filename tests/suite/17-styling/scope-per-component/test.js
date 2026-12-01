import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.per-component"],
	description: "Two components with identical selectors only style their own elements",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.a')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.b')), 'rgb(0, 0, 255)');
	}
});
