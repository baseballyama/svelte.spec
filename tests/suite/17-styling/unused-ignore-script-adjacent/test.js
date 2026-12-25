import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore'],
	description: 'A svelte-ignore comment before a script does not apply to a style element that directly follows the script',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
