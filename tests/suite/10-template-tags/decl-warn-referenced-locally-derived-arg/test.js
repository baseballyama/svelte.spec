import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A read inside the argument of $derived does not emit state_referenced_locally",
	kind: "compile",
	warnings: []
});
