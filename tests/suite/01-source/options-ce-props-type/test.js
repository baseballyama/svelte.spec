import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.props"],
	description: "type must be String, Number, Boolean, Array or Object",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement_props" }
});
