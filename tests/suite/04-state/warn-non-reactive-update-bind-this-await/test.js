import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update-bind-this"],
	description: "bind:this to a plain variable inside an await block warns",
	kind: 'compile-warning',
	warnings: ["non_reactive_update"]
});
