import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "A $state variable does not cause non_reactive_update",
	kind: 'compile',
	warnings: []
});
