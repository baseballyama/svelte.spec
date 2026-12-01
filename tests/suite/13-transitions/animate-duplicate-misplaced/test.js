import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.duplicate', 'animate.missing-key'],
	description: 'Placement errors are reported before animation_duplicate',
	kind: 'compile-error',
	error: { code: 'animation_missing_key' }
});
