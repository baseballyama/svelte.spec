import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.duplicate'],
	description: 'Two animate directives on one element are animation_duplicate',
	kind: 'compile-error',
	error: { code: 'animation_duplicate' }
});
