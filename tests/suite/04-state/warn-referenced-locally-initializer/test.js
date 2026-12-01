import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "Using a state variable as the initial value of another state variable warns",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
