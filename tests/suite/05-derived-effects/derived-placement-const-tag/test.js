import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived as the initializer of a {@const} tag is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
