import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A type annotation in a destructuring state declaration is not a reference to the state variable (port of validator/state-referenced-locally-types)",
	kind: 'compile',
	warnings: []
});
