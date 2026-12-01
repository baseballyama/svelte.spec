import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-name"],
	description: "A member of $props that is not a rune name is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
