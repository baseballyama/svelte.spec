import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.other-values"],
	description: "Without lang=\"ts\", a TypeScript assertion in a template expression is a js_parse_error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
