import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array"],
	description: "Object keys and array elements of a class attribute are its possible classes",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
