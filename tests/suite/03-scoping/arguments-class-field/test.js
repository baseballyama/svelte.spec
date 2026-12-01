import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments in a class field initializer is an ECMA-262 early error and is reported as js_parse_error",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
