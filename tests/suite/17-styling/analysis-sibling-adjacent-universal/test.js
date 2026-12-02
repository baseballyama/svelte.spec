import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Universal selectors with child and adjacent sibling combinators (ported from the reference test css/siblings-combinator-star)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
