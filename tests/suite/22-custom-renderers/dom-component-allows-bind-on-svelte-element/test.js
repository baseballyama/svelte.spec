import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.bind-element","renderer.restrict.dom-components"],
	description: "bind: on svelte:element is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
