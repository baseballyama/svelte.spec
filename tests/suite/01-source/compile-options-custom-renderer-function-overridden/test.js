import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.custom-renderer-function"],
	description: "Near miss: the function is not called when svelte:options sets customRenderer",
	kind: "compile",
	compileOptions: {"experimental":{"customRenderer":() => undefined}},
	warnings: [],
});
