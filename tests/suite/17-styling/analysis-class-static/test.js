import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static"],
	description: "A class selector does not match a static class attribute without the class",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
