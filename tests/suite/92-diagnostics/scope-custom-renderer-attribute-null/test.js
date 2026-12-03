import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'customRenderer={null} in svelte:options makes the component a DOM component although the compile option names a renderer module, so the checks are performed',
	kind: 'compile-warning',
	compileOptions: { experimental: { customRenderer: 'my-renderer' } },
	warnings: ['a11y_missing_attribute']
});
