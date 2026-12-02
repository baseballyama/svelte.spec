import { defineTest } from '#harness';

// ported from svelte/tests/validator/samples/animation-not-in-keyed-each
export default defineTest({
	spec: ['animate.missing-key', 'animate.placement'],
	description: 'In legacy mode, animated elements in an unkeyed each block are rejected with animation_missing_key, which is checked before the number of significant nodes',
	kind: 'compile-error',
	error: { code: 'animation_missing_key' }
});
