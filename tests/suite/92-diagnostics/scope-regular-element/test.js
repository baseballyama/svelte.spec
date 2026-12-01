import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.elements', 'a11y.missing-attribute.required'],
	description: 'An img without alt is reported',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
