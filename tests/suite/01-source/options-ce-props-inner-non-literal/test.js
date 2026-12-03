import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props"],
	description: "A value inside a prop definition that is not a literal",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_props" }
});
