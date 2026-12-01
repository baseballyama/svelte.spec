import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.missing-key'],
	description: 'An animate directive in the {:else} fragment of an unkeyed each block is animation_missing_key',
	kind: 'compile-error',
	error: { code: 'animation_missing_key' }
});
