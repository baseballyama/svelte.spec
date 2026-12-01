import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-usage-instance"],
	description: "Near miss: in the instance script of a legacy-mode component, $state is a store subscription and let x = $state(0) is accepted",
	kind: 'compile',
	warnings: []
});
