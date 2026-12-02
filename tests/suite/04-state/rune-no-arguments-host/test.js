import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.no-arguments"],
	description: "$host takes no arguments",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments' }
});
