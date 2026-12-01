import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived assigned to this.x in a method other than the constructor is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
