import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "The warning also applies to declaration tags of the same block branch",
	kind: "compile-warning",
	warnings: ["state_referenced_locally"]
});
