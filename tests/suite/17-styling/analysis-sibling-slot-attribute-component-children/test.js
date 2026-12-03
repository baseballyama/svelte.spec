import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'An element with a slot attribute in the children of a component does not end the search for an adjacent sibling in those children: it is passed to a slot of the component, so the element before it can be adjacent to what follows the component (expected failure: the reference counts it as an adjacent sibling and reports .b + p as unused)',
	kind: 'compile',
	warnings: []
});
