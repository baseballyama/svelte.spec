import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A const tag that reads a declaration tag of the same block branch does not emit state_referenced_locally",
	kind: "compile",
	warnings: []
});
