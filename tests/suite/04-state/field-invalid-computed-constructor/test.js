import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-computed"],
	description: "this[key] = $state(...) with a non-literal key is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
