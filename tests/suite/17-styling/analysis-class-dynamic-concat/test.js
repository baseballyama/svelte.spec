import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "Chunks without white space between them are concatenated",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
