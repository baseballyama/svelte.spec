import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'No accessibility check is made when compiling for a custom renderer module',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: 'my-renderer' } },
	warnings: []
});
