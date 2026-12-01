import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect.pre used as an argument is rejected",
	kind: 'compile-error',
	error: { code: 'effect_invalid_placement' }
});
