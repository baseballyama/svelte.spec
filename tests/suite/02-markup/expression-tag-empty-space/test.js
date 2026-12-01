import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.empty"],
	description: "An expression tag containing only white space is rejected",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
