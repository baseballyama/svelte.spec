import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'No accessibility check is made when customRenderer in svelte:options names a renderer module, although the compile option alone (true) would render to the DOM',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
