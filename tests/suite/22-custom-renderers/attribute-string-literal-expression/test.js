import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-value"],
	description: "A customRenderer attribute may be an expression tag with a string literal",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
