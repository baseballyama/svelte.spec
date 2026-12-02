import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.unused.warning"],
	description: "An unused last complex selector in a list (ported from the reference test css/unused-selector-trailing)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
