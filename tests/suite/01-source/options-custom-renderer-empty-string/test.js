import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-disabled"],
	description: "An empty-string experimental.customRenderer is accepted by validation but does not count as set",
	kind: "compile-error",
	compileOptions: {"experimental":{"customRenderer":""}},
	error: {"code":"svelte_options_customrenderer_disabled"},
});
