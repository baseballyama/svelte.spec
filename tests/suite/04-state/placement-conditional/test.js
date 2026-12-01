import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state(...) as an operand of a conditional expression is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
