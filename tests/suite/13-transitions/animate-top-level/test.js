import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement'],
	description: 'An animate directive outside an each block is animation_invalid_placement',
	kind: 'compile-error',
	error: { code: 'animation_invalid_placement' }
});
