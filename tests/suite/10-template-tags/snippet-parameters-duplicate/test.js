import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.parameters-invalid"],
	description: "Duplicate parameter names are rejected by the ECMAScript parser",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
