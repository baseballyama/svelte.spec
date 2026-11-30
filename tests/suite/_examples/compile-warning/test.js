import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.compile-warning'],
	description: 'An img without alt emits a11y_missing_attribute',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
