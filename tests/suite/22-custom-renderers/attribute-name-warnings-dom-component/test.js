import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-attribute-name-warnings"],
	description: "The same attributes cause warnings in a component that renders to the DOM",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: ["attribute_avoid_is","attribute_invalid_property_name"]
});
