import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-placement"],
	description: "Text inside table is an error in a component that renders to the DOM",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: true } },
	error: { code: 'node_invalid_placement' }
});
