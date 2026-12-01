import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread", "effect.root.arguments"],
	description: "$effect.root with a spread argument is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
