import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A top-level read of a state variable initialized with a literal warns even if never reassigned",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
