import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-a11y"],
	description: "The same markup emits accessibility warnings in a component that renders to the DOM",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: ["a11y_missing_attribute"]
});
