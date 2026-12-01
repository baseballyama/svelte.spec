import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.arguments"],
	description: "$effect.root() without an argument is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
