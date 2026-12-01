import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A read in a nested block of the same function warns; the function boundary counts, not the block",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
