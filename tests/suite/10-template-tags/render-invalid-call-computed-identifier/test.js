import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.call-apply-bind"],
	description: "A computed member callee whose property is an identifier named call is rejected",
	kind: "compile-error",
	error: {"code":"render_tag_invalid_call_expression"}
});
