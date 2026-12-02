import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element with a slot attribute is skipped by the sibling search (ported from the reference test css/siblings-combinator-slot-named-between-default)",
	kind: 'compile',
	warnings: []
});
