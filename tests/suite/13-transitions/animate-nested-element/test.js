import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement'],
	description: 'An animated element nested in another element of the each body is animation_invalid_placement',
	kind: 'compile-error',
	error: { code: 'animation_invalid_placement' }
});
