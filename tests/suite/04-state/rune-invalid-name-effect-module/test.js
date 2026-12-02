import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-name"],
	description: "An unknown member of $effect is rejected with rune_invalid_name (port of compiler-errors/invalid-rune-name)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
