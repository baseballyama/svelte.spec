import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state(...) as a property value of an object literal is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
