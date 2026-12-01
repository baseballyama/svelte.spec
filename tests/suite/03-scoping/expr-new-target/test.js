import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.strict"],
	description: "new.target is not allowed outside a function",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
