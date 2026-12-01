import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "A rune referenced without being called is rejected",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
