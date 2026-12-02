import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "A rune name referenced without a call in a template expression is rejected with rune_missing_parentheses",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
