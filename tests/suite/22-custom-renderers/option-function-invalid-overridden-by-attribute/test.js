import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.select.function-invalid', 'renderer.select.attribute-null'],
	description: "Near miss: a customRenderer function that would return an invalid value is not called for a component whose svelte:options has a customRenderer attribute, so the component compiles",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: () => 42 } },
	warnings: []
});
