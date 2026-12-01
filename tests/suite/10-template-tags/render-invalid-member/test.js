import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.invalid-expression"],
	description: "A render tag whose expression is a member expression is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_expression"}
});
