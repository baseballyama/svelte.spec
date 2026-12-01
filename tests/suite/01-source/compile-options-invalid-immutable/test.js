import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-Boolean immutable",
	kind: 'compile-error',
	compileOptions: {"immutable":"yes"},
	error: { code: "options_invalid_value" }
});
