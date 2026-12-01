import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A read of a never-reassigned state binding initialized with an object does not emit state_referenced_locally",
	kind: "compile",
	warnings: []
});
