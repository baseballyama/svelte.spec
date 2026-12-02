import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "A plain variable declared inside a function is not a top-level variable and does not warn",
	kind: 'compile',
	warnings: []
});
