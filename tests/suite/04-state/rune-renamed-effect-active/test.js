import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.renamed-effect-active"],
	description: "$effect.active was renamed to $effect.tracking",
	kind: 'compile-error',
	error: { code: 'rune_renamed' }
});
