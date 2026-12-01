import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.boolean"],
	description: "customElement without a value",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement" }
});
