import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'area, html, iframe, img and object need their required attributes',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute']
});
