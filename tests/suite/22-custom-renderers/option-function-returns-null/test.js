import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.select.function-invalid","renderer.select.function"],
	description: "A customRenderer function that returns null is accepted (the component renders to the DOM)",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: () => null } },
	warnings: []
});
