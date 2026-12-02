import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.arguments-state"],
	description: "$state with three arguments is rejected in a Svelte module (port of compiler-errors/runes-wrong-state-args)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
