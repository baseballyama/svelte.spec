import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-renderer-value', 'renderer.select.string'],
	description: "Near miss: an aliased module path that is not relative ($lib/renderer.js) is accepted as the global default",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: '$lib/renderer.js' } },
	warnings: []
});
