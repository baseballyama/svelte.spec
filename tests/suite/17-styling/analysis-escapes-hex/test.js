import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes","css.syntax.accept","css.unused.warning"],
	description: "Hexadecimal escapes in id and class selectors, with their optional white space (ported from the reference test css/unicode-identifier)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
