import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "Without lang=\"ts\", a colon in call arguments is a syntax error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
