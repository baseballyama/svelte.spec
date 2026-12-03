import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'Elements passed as children to a component inside a block, or inside the children of another component, are possible siblings (expected failure: the reference skips such components in the sibling search, reports the selectors as unused and removes their rules)',
	kind: 'runtime',

	test({ target, assert, window }) {
		const colors = [...target.querySelectorAll('p, span')].map((el) => window.getComputedStyle(el).color);
		assert.deepEqual(colors, ['rgb(255, 0, 0)', 'rgb(255, 0, 0)']);
	}
});
