import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.invalid-expression"],
	description: "A parenthesized sequence of calls is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_expression"}
});
