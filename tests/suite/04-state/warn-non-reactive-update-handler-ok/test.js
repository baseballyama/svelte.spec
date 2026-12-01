import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update-handler"],
	description: "A plain variable reassigned and read only in functions does not warn",
	kind: 'compile',
	warnings: []
});
