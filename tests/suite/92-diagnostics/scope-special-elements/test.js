import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'svelte:window, svelte:document, svelte:body and the title of svelte:head are not checked',
	kind: 'compile',
	warnings: []
});
