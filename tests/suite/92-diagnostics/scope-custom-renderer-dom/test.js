import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.custom-renderer'],
	description: 'customRenderer: true (DOM by default) keeps the checks',
	kind: 'compile-warning',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: ['a11y_missing_attribute']
});
