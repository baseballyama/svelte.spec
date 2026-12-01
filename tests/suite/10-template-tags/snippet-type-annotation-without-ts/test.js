import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.type-parameters"],
	description: "A parameter type annotation without lang=\"ts\" is a js_parse_error",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
