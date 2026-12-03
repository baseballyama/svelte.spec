import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "A rule whose sibling combinator relies on an element rendered by svelte:component applies to the element after it (expected failure: the reference ignores svelte:component siblings, reports the selector as unused and removes the rule)",
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('.a'))).color, 'rgb(255, 0, 0)');
	}
});
