import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Adjacent siblings inside, before and after an each block (ported from the reference test css/siblings-combinator-each)",
	kind: 'compile',
	warnings: []
});
