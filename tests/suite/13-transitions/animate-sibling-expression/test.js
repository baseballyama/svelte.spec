import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement'],
	description: 'An animated element with an expression tag sibling is animation_invalid_placement',
	kind: 'compile-error',
	error: { code: 'animation_invalid_placement' }
});
