import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-usage-instance"],
	description: "In a component made legacy by <svelte:options runes={false} />, $state(0) in the instance script is a store subscription call, not rune_invalid_usage (it fails only at run time when no store named state exists)",
	kind: 'compile'
});
