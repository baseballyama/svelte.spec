import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "typeof $state is rejected",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
