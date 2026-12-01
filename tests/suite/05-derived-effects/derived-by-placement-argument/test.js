import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived.by used as a function argument is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
