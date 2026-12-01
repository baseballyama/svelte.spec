import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-Boolean customElement",
	kind: 'compile-error',
	compileOptions: {"customElement":"my-element"},
	error: { code: "options_invalid_value" }
});
