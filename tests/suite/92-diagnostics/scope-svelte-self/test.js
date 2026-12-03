import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'The attributes of svelte:self are not checked (legacy mode)',
	kind: 'compile',
	warnings: []
});
