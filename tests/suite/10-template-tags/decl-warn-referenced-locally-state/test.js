import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A declaration tag initializer that reads a primitive state binding of a declaration tag of the same fragment emits state_referenced_locally",
	kind: "compile-warning",
	warnings: ["state_referenced_locally"]
});
