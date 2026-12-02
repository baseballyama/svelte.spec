import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "General siblings across the boundary of an each block that may repeat or be empty (ported from the reference test css/general-siblings-combinator-each-2)",
	kind: 'compile',
	warnings: []
});
