import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-renderer-value', 'renderer.select.string'],
	description: "Near miss: a module path that begins with a dot but is not relative (.hidden/renderer.js) is accepted as the global default",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: '.hidden/renderer.js' } },
	warnings: []
});
