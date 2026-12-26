import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.invalid-target"],
	description: "A compound assignment to an array literal in parentheses is rejected although the script has lang=\"ts\" (expected failure: the reference throws an error without a code)",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
