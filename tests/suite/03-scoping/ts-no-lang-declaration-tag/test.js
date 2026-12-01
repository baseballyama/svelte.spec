import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "Without lang=\"ts\", a type annotation in a declaration tag is rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
