import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.warning","css.syntax.nested-rules"],
	description: "A rule containing only an at-rule is reported when unused (ported from the reference test css/unused-nested-at-rule)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
