import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "General siblings with an each block in an else branch (ported from the reference test css/general-siblings-combinator-if-not-exhaustive-with-each)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
