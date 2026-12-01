import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.props"],
	description: "Each prop definition must be an object literal",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement_props" }
});
