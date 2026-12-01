import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "A reassigned plain variable of the module script read by the template warns",
	kind: 'compile-warning',
	warnings: ["non_reactive_update"]
});
