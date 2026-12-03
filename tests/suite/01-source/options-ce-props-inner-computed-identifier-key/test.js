import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props"],
	description: "A computed identifier key inside a prop definition",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_props" }
});
