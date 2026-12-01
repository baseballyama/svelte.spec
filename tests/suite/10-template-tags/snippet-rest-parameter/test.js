import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.rest-parameter"],
	description: "A rest parameter is rejected with snippet_invalid_rest_parameter",
	kind: "compile-error",
	error: {"code":"snippet_invalid_rest_parameter"}
});
