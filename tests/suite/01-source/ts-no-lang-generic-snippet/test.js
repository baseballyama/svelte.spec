import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "Without lang=\"ts\", type parameters and annotations of a snippet are a syntax error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
