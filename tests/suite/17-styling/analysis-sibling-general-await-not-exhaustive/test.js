import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "General siblings around await blocks that may render nothing (ported from the reference test css/general-siblings-combinator-await-not-exhaustive)",
	kind: 'compile',
	warnings: []
});
