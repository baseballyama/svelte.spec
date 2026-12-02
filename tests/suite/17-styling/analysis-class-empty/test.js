import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static","css.unused.warning"],
	description: "An empty class attribute contains no class (ported from the reference test css/empty-class)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
