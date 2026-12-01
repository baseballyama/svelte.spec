import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.props"],
	description: "attribute must be a string",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement_props" }
});
