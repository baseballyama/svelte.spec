import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.custom-renderer-value', 'renderer.select.string'],
	description: "Near miss: an absolute Windows path with a drive letter (C:\\project\\renderer.js) is accepted as the global default; the backslash rule applies only to .\\ and ..\\ at the start",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: 'C:\\project\\renderer.js' } },
	warnings: []
});
