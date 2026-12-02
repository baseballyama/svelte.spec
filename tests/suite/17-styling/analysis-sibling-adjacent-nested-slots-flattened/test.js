import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Nested slots without white space are transparent for the sibling search (ported from the reference test css/siblings-combinator-nested-slots-flattened)",
	kind: 'compile',
	warnings: []
});
