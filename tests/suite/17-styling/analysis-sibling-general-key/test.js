import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "General siblings around a key block (ported from the reference test css/general-siblings-combinator-key)",
	kind: 'compile',
	warnings: []
});
