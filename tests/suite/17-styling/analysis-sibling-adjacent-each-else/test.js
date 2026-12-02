import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "An each block with else renders its body or its else branch (ported from the reference test css/siblings-combinator-each-else)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
