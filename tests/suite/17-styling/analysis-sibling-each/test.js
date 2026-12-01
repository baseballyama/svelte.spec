import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "In an each block an element may be preceded by elements of the previous iteration",
	kind: 'compile',
	warnings: []
});
