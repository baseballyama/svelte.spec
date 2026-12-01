import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.custom-renderer"],
	description: "An HTML tag in a component compiled for a custom renderer module is rejected",
	kind: "compile-error",
	compileOptions: {"experimental":{"customRenderer":"my-renderer"}},
	error: {"code":"incompatible_with_custom_renderer"}
});
