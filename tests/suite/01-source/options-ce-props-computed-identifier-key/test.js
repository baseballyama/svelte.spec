import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props"],
	description: "A props entry with a computed key that is an identifier",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_props" }
});
