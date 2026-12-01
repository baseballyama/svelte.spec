import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.renamed-state-frozen"],
	description: "$state.frozen was renamed to $state.raw",
	kind: 'compile-error',
	error: { code: 'rune_renamed' }
});
