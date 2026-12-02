import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-name"],
	description: "A member of $state.raw is not a rune name and is rejected with rune_invalid_name",
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
