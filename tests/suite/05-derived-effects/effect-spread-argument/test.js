import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread", "effect.arguments"],
	description: "$effect with a spread argument is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
