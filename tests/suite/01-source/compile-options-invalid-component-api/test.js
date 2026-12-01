import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for compatibility.componentApi 3",
	kind: 'compile-error',
	compileOptions: {"compatibility":{"componentApi":3}},
	error: { code: "options_invalid_value" }
});
