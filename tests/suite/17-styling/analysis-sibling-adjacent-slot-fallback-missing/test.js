import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "A slot may render nothing, so elements around it may be adjacent (ported from the reference test css/siblings-combinator-missing-fallback)",
	kind: 'compile',
	warnings: []
});
