import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry"],
	description: "Each unused complex selector of a list is reported",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
