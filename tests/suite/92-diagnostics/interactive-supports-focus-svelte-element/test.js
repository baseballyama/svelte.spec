import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'svelte:element is static and is checked',
	kind: 'compile-warning',
	warnings: ['a11y_interactive_supports_focus']
});
