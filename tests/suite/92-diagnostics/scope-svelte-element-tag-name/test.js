import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.svelte-element'],
	description: 'The tag name of svelte:element is svelte:element, not the value of this',
	kind: 'compile',
	warnings: []
});
