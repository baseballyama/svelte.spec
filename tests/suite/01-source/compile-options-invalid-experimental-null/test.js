import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.invalid-value"],
	description: "experimental: null is not an object and is rejected (only undefined selects the default)",
	kind: "compile-error",
	compileOptions: {"experimental":null},
	error: {"code":"options_invalid_value"},
});
