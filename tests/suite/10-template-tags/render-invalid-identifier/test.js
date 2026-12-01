import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.invalid-expression"],
	description: "A render tag whose expression is an identifier is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_expression"}
});
