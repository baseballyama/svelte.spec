import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.warning"],
	description: "A class selector that matches no element is unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
