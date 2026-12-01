import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.attribute'],
	description: 'svelte:fragment may not have directives other than let:',
	kind: 'compile-error',
	error: { code: 'svelte_fragment_invalid_attribute' }
});
