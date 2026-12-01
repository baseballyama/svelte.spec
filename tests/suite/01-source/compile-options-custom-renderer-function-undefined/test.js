import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.custom-renderer-function"],
	description: "An experimental.customRenderer function that returns undefined is rejected",
	kind: "compile-error",
	compileOptions: {"experimental":{"customRenderer":() => undefined}},
	error: {"code":"options_invalid_value"},
});
