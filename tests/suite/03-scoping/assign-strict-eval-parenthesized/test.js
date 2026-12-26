import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.invalid-target"],
	description: "An assignment to eval in parentheses is rejected in a component without TypeScript",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
