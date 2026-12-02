import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Nested slots are transparent for general siblings (ported from the reference test css/general-siblings-combinator-nested-slots)",
	kind: 'compile',
	warnings: []
});
