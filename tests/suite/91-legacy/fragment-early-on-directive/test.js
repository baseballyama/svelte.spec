import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.attribute'],
	description: 'An on: directive on svelte:fragment is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_fragment_invalid_attribute' }
});
