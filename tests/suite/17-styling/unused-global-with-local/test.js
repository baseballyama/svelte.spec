import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.global"],
	description: "A selector with a scoped part that matches nothing is reported even if it contains :global(...)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
