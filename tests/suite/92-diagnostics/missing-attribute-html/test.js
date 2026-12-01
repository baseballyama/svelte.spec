import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'html needs lang',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
