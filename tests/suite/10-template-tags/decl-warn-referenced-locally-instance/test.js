import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "Declaration tag and const tag reads of instance-script state do not emit state_referenced_locally",
	kind: "compile",
	warnings: []
});
