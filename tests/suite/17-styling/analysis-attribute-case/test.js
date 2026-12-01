import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-case"],
	description: "Values of case-insensitive HTML attributes and selectors with the i flag are compared case-insensitively; the s flag forces case-sensitivity",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
