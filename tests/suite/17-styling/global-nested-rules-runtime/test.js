import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.nested-rules"],
	description: "Rules nested in a global rule are scoped and get the (0,1,0): the nested rule (0,2,1) beats an earlier global rule of specificity (0,2,1), which it would not without the added (0,1,0)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 0)');
	}
});
