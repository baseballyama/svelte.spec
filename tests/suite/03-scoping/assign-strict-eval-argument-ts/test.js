import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.invalid-target"],
	description: "An assignment to eval in an argument list is rejected although the script has lang=\"ts\" (expected failure: the reference accepts it)",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
