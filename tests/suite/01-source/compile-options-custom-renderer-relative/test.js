import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.custom-renderer-value"],
	description: "experimental.customRenderer cannot be a relative path",
	kind: 'compile-error',
	compileOptions: {"experimental":{"customRenderer":"./renderer.js"}},
	error: { code: "options_invalid_value" }
});
