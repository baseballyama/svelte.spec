import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect inside a sequence expression statement is rejected",
	kind: 'compile-error',
	error: { code: 'effect_invalid_placement' }
});
