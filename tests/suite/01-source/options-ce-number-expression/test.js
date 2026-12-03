import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.non-object"],
	description: "customElement={42} is neither null nor an object literal",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement" }
});
