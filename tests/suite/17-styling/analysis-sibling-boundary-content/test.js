import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling', 'css.analysis.sibling-boundary'],
	description: 'The content of a svelte:boundary is rendered at its place, so its elements are possible siblings of the elements before and after the boundary (expected failure: the reference ignores svelte:boundary in the sibling search, reports the selectors as unused and removes their rules)',
	kind: 'runtime',
	warnings: [],

	test({ target, assert, window }) {
		for (const sel of ['.b', '.d']) {
			assert.equal(window.getComputedStyle(target.querySelector(sel)).color, 'rgb(255, 0, 0)');
		}
	}
});
