import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update-bind-this"],
	description: "Only the plain variable bound in a block warns; one bound outside blocks and a state variable do not (port of validator/runes-referenced-nonstate-bind-this)",
	kind: 'compile-warning',
	warnings: ["non_reactive_update"]
});
