import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props"],
	description: "A shorthand props property whose value is an identifier, not an object literal",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement_props" }
});
