import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.invalid-target"],
	description: "An assignment to a call is a syntax error",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
