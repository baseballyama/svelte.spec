import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-placement"],
	description: "HTML content-model restrictions do not apply to elements",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
