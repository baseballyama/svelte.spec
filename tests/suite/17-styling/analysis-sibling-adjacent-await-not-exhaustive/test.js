import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An await block without some branch may render nothing, so elements around it may be adjacent (ported from the reference test css/siblings-combinator-await-not-exhaustive)",
	kind: 'compile',
	warnings: []
});
