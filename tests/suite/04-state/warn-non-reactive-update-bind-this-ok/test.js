import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update-bind-this"],
	description: "bind:this to a plain variable outside blocks does not warn",
	kind: 'compile',
	warnings: []
});
