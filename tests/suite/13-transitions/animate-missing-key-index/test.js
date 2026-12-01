import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.missing-key'],
	description: 'An each block with only an index is not keyed: animation_missing_key',
	kind: 'compile-error',
	error: { code: 'animation_missing_key' }
});
