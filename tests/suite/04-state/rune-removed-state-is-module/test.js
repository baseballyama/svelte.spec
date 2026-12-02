import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.removed-state-is"],
	description: "$state.is is rejected with rune_removed in a Svelte module",
	kind: 'compile-error',
	error: { code: 'rune_removed' }
});
