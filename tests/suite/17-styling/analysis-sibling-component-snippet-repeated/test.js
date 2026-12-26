import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description:
		'The analysis assumes that a component renders a snippet that it receives at most once, so a sibling combinator between two renders of it is unused',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
