import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.ignore"],
	description: "A svelte-ignore comment before the style element suppresses css_unused_selector",
	kind: 'compile',
	warnings: []
});
