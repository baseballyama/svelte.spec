import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.case-sensitive"],
	description: "<SCRIPT lang=\"ts\"> does not enable TypeScript (case-sensitive)",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
