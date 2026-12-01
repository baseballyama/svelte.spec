import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.custom-renderer","renderer.restrict.dom-components"],
	description: "{@html} is accepted in a component that renders to the DOM while the feature is enabled",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
