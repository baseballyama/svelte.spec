import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'An element with a slot attribute in the children of a component does not end the search for an adjacent sibling in those children, so .b + p applies to the p that follows the component (expected failure: the reference reports the selector as unused and removes its rule)',
	kind: 'runtime',

	test({ target, assert, window }) {
		const p = target.querySelector('p');
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
	}
});
