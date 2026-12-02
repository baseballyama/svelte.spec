import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "Mutating a property of a state proxy is not a reassignment and does not warn (port of validator/runes-referenced-nonstate-2)",
	kind: 'compile',
	warnings: []
});
