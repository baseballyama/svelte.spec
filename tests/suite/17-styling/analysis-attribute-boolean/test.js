import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "A boolean attribute matches an attribute selector without a value only",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
