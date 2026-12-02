import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update","state.warn.non-reactive-update-handler"],
	description: "Each reassigned plain variable read by the template warns once; one only read in a handler does not (port of validator/runes-referenced-nonstate)",
	kind: 'compile-warning',
	warnings: ["non_reactive_update","non_reactive_update"]
});
