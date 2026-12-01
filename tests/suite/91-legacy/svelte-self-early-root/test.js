import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement'],
	description: 'svelte:self at the top level of the template is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_self_invalid_placement' }
});
