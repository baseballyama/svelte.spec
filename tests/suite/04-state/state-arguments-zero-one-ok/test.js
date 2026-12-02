import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.arguments-state"],
	description: "Near miss: $state and $state.raw with zero or one argument are accepted",
	kind: 'compile',
	warnings: []
});
