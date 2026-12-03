import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'When the function form of the compile option returns null, the component renders to the DOM and the checks are performed',
	kind: 'compile-warning',
	compileOptions: { experimental: { customRenderer: () => null } },
	warnings: ['a11y_missing_attribute']
});
