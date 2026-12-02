import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "An each block may be empty or repeat, so the last element of an iteration may precede the first one (ported from the reference test css/siblings-combinator-each-2)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
