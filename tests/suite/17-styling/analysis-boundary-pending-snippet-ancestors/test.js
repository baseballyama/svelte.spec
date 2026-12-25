import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.snippet', 'css.analysis.boundary-snippet'],
	description: 'The pending snippet of a svelte:boundary is rendered at the place of the boundary, so the ancestors of the boundary are ancestors of the elements of the snippet (expected failure: the reference finds no render site for the snippet, reports the selector as unused and removes the rule)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	warnings: [],

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(target.querySelector('.pending')).color, 'rgb(255, 0, 0)');
	}
});
