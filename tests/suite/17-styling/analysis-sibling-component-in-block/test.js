import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: "Elements passed as children to a component inside a block, or inside the children of another component, are possible siblings (expected failure: the reference skips such components in the sibling search)",
	kind: 'compile',
	warnings: []
});
