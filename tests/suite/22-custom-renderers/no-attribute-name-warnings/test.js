import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.no-attribute-name-warnings"],
	description: "The is attribute and React-style attribute names do not cause warnings",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
