import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'No accessibility check is made when the function form of the compile option returns a renderer module for the component',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: () => 'my-renderer' } },
	warnings: []
});
