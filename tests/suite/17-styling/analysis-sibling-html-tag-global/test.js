import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling', 'css.analysis.sibling-html'],
	description: 'An {@html ...} tag may render any elements, like a component or a render tag, so a selector that is global up to a sibling combinator may apply to the element after the tag (expected failure: the reference ignores the tag in the sibling search, reports the selector as unused and removes the rule)',
	kind: 'runtime',
	warnings: [],

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(target.querySelector('p')).color, 'rgb(255, 0, 0)');
	}
});
