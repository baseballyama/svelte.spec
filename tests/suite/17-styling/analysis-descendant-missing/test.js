import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant"],
	description: "A descendant selector whose ancestor is not present is unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
