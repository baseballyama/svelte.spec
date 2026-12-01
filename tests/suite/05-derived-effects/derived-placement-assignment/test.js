import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived as the right-hand side of a plain assignment is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
