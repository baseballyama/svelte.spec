import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.parameters-invalid"],
	description: "await is not a valid parameter name",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
