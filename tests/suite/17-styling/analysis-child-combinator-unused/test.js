import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.unused.warning"],
	description: "Child and descendant combinators with universal subjects (ported from the reference test css/unused-selector-child-combinator)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
