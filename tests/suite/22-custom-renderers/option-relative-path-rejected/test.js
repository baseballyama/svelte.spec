import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.custom-renderer-value"],
	description: "A relative module path as the global default is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: '../renderer.js' } },
	error: { code: 'options_invalid_value' }
});
