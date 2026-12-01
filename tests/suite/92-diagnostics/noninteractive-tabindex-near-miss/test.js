import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-tabindex'],
	description: 'Negative or non-numeric tabindex, interactive roles and elements, and svelte:element are fine',
	kind: 'compile',
	warnings: []
});
