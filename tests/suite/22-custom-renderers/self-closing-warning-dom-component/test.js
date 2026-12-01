import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-self-closing-warning"],
	description: "A self-closing div causes a warning in a component that renders to the DOM",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: ["element_invalid_self_closing_tag"]
});
