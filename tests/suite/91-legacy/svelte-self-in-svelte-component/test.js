import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement'],
	description: 'svelte:self may be placed in the content of svelte:component',
	kind: 'compile'
});
