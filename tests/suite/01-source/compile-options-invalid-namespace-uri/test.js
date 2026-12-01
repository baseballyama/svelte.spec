import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a namespace URI (only accepted in <svelte:options>)",
	kind: 'compile-error',
	compileOptions: {"namespace":"http://www.w3.org/2000/svg"},
	error: { code: "options_invalid_value" }
});
