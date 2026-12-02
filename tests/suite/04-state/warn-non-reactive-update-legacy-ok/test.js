import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "non_reactive_update is a runes-mode warning: a reassigned top-level let in a legacy component is legacy state and does not warn",
	kind: 'compile',
	warnings: []
});
