import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static","css.analysis.type","css.unused.warning"],
	description: "Class selectors against a svelte:element (ported from the reference test css/dynamic-element)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
