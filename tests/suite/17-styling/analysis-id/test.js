import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.id"],
	description: "An id selector matches only a possible id",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
