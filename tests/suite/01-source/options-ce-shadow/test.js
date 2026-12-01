import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.shadow"],
	description: "shadow must be \"open\", \"none\" or an object literal",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement_shadow" }
});
