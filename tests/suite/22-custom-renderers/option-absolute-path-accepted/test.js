import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-renderer-value', 'renderer.select.string'],
	description: "Near miss: an absolute module path is accepted as the global default",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: '/src/renderer.js' } },
	warnings: []
});
