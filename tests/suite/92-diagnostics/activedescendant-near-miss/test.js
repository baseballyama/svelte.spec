import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-activedescendant'],
	description: 'tabindex, an interactive element, a spread or svelte:element suppress the warning',
	kind: 'compile',
	warnings: []
});
