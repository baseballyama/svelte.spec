import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.ignore"],
	description: "A svelte-ignore comment inside the style sheet has no effect",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
