import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.missing-key'],
	description: 'An animated element in an unkeyed each block is animation_missing_key',
	kind: 'compile-error',
	error: { code: 'animation_missing_key' }
});
