import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "lang=\"ts' (mismatched quotes) does not match R, so TypeScript syntax is rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
