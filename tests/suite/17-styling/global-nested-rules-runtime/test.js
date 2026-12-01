import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.nested-rules"],
	description: "Rules nested in a global rule are scoped",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(0, 0, 255)');
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 0)');
	}
});
