import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-name"],
	description: "An unknown member of $state used as a class field value is rejected with rune_invalid_name, even if a class named State exists (port of compiler-errors/invalid-rune-name-shadowed)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
