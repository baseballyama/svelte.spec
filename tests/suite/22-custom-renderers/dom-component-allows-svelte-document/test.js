import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.special-elements","renderer.restrict.dom-components"],
	description: "svelte:document is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
