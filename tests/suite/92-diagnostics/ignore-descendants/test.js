import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'The ignored codes of an element apply to its descendants',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
