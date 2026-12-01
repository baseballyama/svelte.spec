import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "A rune without parentheses is rejected in a Svelte module",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
