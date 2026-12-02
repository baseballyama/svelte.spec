import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread"],
	description: "A spread argument of $derived is rejected with rune_invalid_spread (port of validator/rune-invalid-spread-derived)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
