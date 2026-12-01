import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.strict"],
	description: "with is not allowed: template expressions are strict mode code",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
