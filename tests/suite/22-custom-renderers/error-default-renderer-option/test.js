import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.bind-element","renderer.select.function"],
	description: "The restrictions apply to a component whose renderer comes from the compile option",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => './renderer.js' } },
	error: { code: 'incompatible_with_custom_renderer' }
});
