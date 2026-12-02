import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.unused.warning"],
	description: "An unused complex selector in the middle of a list (ported from the reference test css/unused-selector-in-between)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
