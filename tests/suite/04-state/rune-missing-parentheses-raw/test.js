import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "A member rune ($state.raw) referenced without a call is rejected with rune_missing_parentheses",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
