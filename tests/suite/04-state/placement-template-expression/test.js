import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state(...) in a template expression is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
