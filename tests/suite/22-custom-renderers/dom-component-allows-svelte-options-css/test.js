import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.css-injected","renderer.restrict.dom-components"],
	description: "svelte:options css=\"injected\" is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
