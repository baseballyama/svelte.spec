import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-a11y"],
	description: "Accessibility warnings are not emitted for the elements of a component that uses a custom renderer",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
