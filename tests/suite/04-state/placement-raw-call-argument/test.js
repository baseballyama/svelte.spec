import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state.raw(...) as a call argument is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
