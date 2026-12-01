import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-self-closing-warning"],
	description: "Self-closing non-void elements do not cause a warning",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
