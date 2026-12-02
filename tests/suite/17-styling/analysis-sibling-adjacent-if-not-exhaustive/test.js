import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "An if block without else may render nothing (ported from the reference test css/siblings-combinator-if-not-exhaustive)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
