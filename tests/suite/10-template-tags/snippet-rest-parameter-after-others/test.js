import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.rest-parameter"],
	description: "A rest parameter after other parameters is rejected",
	kind: "compile-error",
	error: {"code":"snippet_invalid_rest_parameter"}
});
