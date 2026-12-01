import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "Without lang=\"ts\", a satisfies expression is rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
