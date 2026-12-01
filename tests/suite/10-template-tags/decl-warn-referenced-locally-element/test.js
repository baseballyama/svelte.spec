import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A declaration tag inside an element that reads a declaration tag of the enclosing fragment does not emit state_referenced_locally",
	kind: "compile",
	warnings: []
});
