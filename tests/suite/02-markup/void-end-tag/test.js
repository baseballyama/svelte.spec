import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.void.end-tag"],
	description: "An end tag for a void element is rejected",
	kind: "compile-error",
	error: {"code":"void_element_invalid_content"}
});
