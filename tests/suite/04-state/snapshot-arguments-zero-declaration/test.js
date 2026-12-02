import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.arguments-snapshot"],
	description: "$state.snapshot() as a declaration initializer is rejected with rune_invalid_arguments_length (port of compiler-errors/runes-wrong-state-snapshot-args)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
