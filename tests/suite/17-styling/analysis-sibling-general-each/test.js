import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "General siblings inside, before and after an each block (ported from the reference test css/general-siblings-combinator-each)",
	kind: 'compile',
	warnings: []
});
