import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread"],
	description: "A spread argument to $state.snapshot is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
