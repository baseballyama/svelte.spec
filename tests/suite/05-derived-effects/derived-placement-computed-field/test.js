import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived as a computed class field initializer is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
