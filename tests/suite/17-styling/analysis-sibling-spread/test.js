import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.analysis.spread"],
	description: "A sibling selector applies to an element with a spread attribute (ported from the reference test css/siblings-combinator-with-spread)",
	kind: 'compile',
	warnings: []
});
