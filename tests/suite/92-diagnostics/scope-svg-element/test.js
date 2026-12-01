import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.elements', 'a11y.missing-attribute.href'],
	description: 'An a element in SVG is checked like any other element',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
