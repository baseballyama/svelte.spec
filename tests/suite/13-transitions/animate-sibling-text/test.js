import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement'],
	description: 'An animated element with a non-white-space text sibling is animation_invalid_placement',
	kind: 'compile-error',
	error: { code: 'animation_invalid_placement' }
});
