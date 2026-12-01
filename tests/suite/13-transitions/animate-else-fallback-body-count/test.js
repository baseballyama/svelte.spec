import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement', 'animate.else-fallback'],
	description: 'An animate directive in the {:else} fragment is animation_invalid_placement when the body has two significant nodes',
	kind: 'compile-error',
	error: { code: 'animation_invalid_placement' }
});
