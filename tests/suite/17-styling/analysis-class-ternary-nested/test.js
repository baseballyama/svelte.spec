import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic","css.unused.warning"],
	description: "Nested conditional expressions in a class attribute (ported from the reference test css/unused-selector-ternary-nested)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
