import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread"],
	description: "A spread argument of $state is rejected in a Svelte module",
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
