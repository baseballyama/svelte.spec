import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.invalid-value"],
	description: "compatibility: null is not an object and is rejected",
	kind: "compile-error",
	compileOptions: {"compatibility":null},
	error: {"code":"options_invalid_value"},
});
