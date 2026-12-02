import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-directive","css.unused.warning"],
	description: "class: directives provide their class, with or without a class attribute (ported from the reference test css/class-directive)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
