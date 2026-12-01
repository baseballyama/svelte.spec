import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "A type annotation without lang=\"ts\" is a syntax error",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
