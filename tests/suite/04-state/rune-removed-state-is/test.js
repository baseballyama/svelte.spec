import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.removed-state-is"],
	description: "$state.is was removed",
	kind: 'compile-error',
	error: { code: 'rune_removed' }
});
