import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.renamed-effect-active"],
	description: "$effect.active is rejected with rune_renamed",
	kind: 'compile-error',
	error: { code: 'rune_renamed' }
});
