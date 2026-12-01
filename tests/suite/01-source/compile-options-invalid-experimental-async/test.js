import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-Boolean experimental.async",
	kind: 'compile-error',
	compileOptions: {"experimental":{"async":1}},
	error: { code: "options_invalid_value" }
});
