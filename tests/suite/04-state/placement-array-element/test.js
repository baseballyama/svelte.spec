import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state(...) as an element of an array literal is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
