import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.special-elements"],
	description: "svelte:document is an error in a component that uses a custom renderer",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: true } },
	error: { code: 'incompatible_with_custom_renderer' }
});
