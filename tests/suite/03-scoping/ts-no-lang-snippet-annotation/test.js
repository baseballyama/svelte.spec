import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "Without lang=\"ts\", a type annotation on a snippet parameter is rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
