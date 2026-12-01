import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn-compound","css.global.fn"],
	description: ":global(.y) followed only by an unscoped pseudo-class is global and matches elements of other components",
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 255)');
		assert.equal(color(target.querySelector('.second')), 'rgb(0, 0, 0)');
	}
});
