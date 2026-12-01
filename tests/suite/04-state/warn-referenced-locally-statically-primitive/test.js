import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A binary expression or a variable initialized with a literal counts as statically non-proxyable",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally", "state_referenced_locally"]
});
