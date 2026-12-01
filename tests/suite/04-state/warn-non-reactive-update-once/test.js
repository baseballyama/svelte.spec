import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "non_reactive_update is emitted once per variable",
	kind: 'compile-warning',
	warnings: ["non_reactive_update"]
});
