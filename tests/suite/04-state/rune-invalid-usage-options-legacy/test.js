import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-usage"],
	description: "With <svelte:options runes={false} />, $state(0) in the module script is rejected with rune_invalid_usage",
	kind: 'compile-error',
	error: { code: 'rune_invalid_usage' }
});
