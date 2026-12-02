import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate'],
	description: 'Two out: directives on a svelte:element are rejected with transition_duplicate',
	kind: 'compile-error',
	error: { code: 'transition_duplicate' }
});
