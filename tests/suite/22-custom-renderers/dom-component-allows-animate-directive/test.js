import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.animate","renderer.restrict.dom-components"],
	description: "animate: is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
