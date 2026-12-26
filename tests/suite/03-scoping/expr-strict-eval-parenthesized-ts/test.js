import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.strict","scope.assign.invalid-target"],
	description: "An assignment to eval in parentheses in a template expression is rejected although the script has lang=\"ts\" (expected failure: the reference accepts it)",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
