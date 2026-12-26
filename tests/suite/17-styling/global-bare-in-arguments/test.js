import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.block-inline'],
	description: 'In the arguments of a pseudo-class, a bare :global starts no global block: the relative selectors after it are scoped, the simple selectors in its own compound selector are not',
	kind: 'runtime',

	test({ target, assert, window }) {
		const style = (/** @type {string} */ selector) => window.getComputedStyle(target.querySelector(selector));
		assert.equal(style('.own').color, 'rgb(255, 0, 0)');
		assert.equal(style('.child').color, 'rgb(0, 0, 0)');
		assert.equal(style('.c').backgroundColor, 'rgb(255, 0, 0)');
	}
});
