import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect used as a variable initializer is rejected",
	kind: 'compile-error',
	error: { code: 'effect_invalid_placement' }
});
