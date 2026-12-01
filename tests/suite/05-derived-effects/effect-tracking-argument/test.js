import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.no-arguments"],
	description: "$effect.tracking with an argument is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments' }
});
