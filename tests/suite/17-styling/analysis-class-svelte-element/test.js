import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static"],
	description: "A class selector does not match a svelte:element without a class attribute",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
