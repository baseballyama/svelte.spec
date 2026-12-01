import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A top-level read of a raw state variable warns",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
