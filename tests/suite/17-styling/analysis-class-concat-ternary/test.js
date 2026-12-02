import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic","css.unused.warning"],
	description: "Possible class names of text concatenated with nested conditional expressions (ported from the reference test css/unused-selector-string-concat)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
