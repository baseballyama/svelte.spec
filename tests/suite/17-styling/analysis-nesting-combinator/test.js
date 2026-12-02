import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting","css.unused.warning"],
	description: "Nested rules that begin with a combinator (ported from the reference test css/nested-css-combinator)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
