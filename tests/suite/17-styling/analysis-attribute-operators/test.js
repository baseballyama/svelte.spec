import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "Attribute selector matchers are evaluated against static values",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
