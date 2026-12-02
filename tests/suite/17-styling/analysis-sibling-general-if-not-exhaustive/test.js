import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "General siblings around an if block without else (ported from the reference test css/general-siblings-combinator-if-not-exhaustive)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
