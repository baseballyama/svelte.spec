import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.type"],
	description: "A type selector does not match other elements",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
