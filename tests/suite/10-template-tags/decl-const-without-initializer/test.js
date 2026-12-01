import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "A const declaration without initializer is rejected",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
