import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A const tag initializer that reads a state binding of a top-level declaration tag emits state_referenced_locally",
	kind: "compile-warning",
	warnings: ["state_referenced_locally"]
});
