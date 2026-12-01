import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.arguments-snapshot"],
	description: "$state.snapshot requires exactly one argument",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
