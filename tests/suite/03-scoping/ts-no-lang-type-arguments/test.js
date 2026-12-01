import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "Without lang=\"ts\", type arguments of a call are rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
