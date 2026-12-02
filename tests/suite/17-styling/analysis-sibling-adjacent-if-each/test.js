import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "An each block inside an else branch may be empty or repeat (ported from the reference test css/siblings-combinator-if-not-exhaustive-with-each)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
