import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.svelte-head"],
	description: "Elements inside svelte:head are not matched",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
