import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.no-space-after-equals"],
	description: "R does not match lang= \"ts\"; the later start tag with lang=\"ts\" decides",
	kind: "compile",
	warnings: []
});
