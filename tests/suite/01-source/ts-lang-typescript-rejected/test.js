import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.other-values"],
	description: "lang=\"typescript\" does not enable TypeScript",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
