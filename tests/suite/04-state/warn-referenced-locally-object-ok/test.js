import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally-object"],
	description: "State that is never reassigned and holds an object, a call result or nothing does not warn",
	kind: 'compile',
	warnings: []
});
