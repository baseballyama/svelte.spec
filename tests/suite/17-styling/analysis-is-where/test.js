import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.is-where","css.unused.in-is"],
	description: "An argument of :is(...) that matches no element is reported",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
