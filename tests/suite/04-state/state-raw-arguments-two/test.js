import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.arguments-state"],
	description: "$state.raw takes zero or one arguments",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
