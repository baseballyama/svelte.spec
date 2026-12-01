import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Present properties, semantic role elements, spreads and svelte:element suppress the warning',
	kind: 'compile',
	warnings: []
});
