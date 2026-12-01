import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.invalid-expression"],
	description: "An optional chain that ends with a property access is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_expression"}
});
