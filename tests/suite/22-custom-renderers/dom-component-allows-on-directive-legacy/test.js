import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.on-directive","renderer.restrict.dom-components"],
	description: "on: (legacy mode) is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
