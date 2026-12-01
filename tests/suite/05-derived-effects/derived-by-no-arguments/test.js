import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.arguments"],
	description: "$derived.by() without an argument is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
