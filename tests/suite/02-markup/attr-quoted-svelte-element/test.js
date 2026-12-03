import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.quoted'],
	description: 'No attribute_quoted warning on svelte:element (near miss)',
	kind: 'compile',
	warnings: []
});
