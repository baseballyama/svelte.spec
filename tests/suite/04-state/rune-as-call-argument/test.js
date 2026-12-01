import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses-argument"],
	description: "A rune passed as an argument is rejected (expected failure: the reference accepts it)",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
