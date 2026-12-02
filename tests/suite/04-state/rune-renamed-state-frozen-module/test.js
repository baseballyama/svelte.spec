import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.renamed-state-frozen"],
	description: "$state.frozen is rejected with rune_renamed in a Svelte module",
	kind: 'compile-error',
	error: { code: 'rune_renamed' }
});
