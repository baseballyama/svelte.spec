import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-operator"],
	description: "A chained assignment of $state(...) is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
