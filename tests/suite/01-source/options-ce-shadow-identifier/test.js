import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.shadow"],
	description: "shadow whose value is an identifier",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_shadow" }
});
