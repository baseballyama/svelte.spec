import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "A rune used as a template tag is rejected",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
