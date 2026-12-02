import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.unused.warning"],
	description: "Unused complex selectors before and after a used one in a list (ported from the reference test css/unused-selector-leading)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
