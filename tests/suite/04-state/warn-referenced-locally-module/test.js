import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "state_referenced_locally applies in Svelte modules",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
