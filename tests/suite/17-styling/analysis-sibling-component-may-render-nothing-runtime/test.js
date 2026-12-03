import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'A rule whose sibling combinator relies on a component inside a block rendering nothing applies to the element after the block',
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('.a'))).color, 'rgb(255, 0, 0)');
	}
});
