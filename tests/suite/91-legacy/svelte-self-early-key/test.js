import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement'],
	description: 'svelte:self inside a key block (with no if, each, snippet or component ancestor) is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_self_invalid_placement' }
});
