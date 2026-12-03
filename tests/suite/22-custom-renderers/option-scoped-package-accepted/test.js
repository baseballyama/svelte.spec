import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-renderer-value', 'renderer.select.string'],
	description: "Near miss: a scoped package name (@scope/renderer) is accepted as the global default",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: '@scope/renderer' } },
	warnings: []
});
