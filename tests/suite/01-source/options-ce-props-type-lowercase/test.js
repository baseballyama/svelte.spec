import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props"],
	description: "The type names are case-sensitive: \"string\" is rejected",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_props" }
});
