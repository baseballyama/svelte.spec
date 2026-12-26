import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "R does not match the start tag with lang=\"\", so the later lang=\"ts\" decides",
	kind: "compile",
	warnings: []
});
