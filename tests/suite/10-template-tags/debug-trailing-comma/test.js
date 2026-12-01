import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.syntax"],
	description: "A trailing comma is rejected by the ECMAScript parser",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
