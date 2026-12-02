import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore', 'css.unused.warning'],
	description: 'A svelte-ignore comment that does not list css_unused_selector does not suppress it',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
