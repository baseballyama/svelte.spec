import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Empty slots between two elements may render nothing (ported from the reference test css/siblings-combinator-slots-between)",
	kind: 'compile',
	warnings: []
});
