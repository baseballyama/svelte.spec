import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "Without lang=\"ts\", a generic snippet with an annotated parameter is rejected",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
