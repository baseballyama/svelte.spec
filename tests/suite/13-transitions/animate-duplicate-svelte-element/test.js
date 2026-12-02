import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.duplicate'],
	description: 'Two animate directives on a svelte:element are rejected with animation_duplicate',
	kind: 'compile-error',
	error: { code: 'animation_duplicate' }
});
