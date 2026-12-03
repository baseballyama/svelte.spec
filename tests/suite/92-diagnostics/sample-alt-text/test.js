import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required', 'a11y.missing-attribute.input-image'],
	description: 'img, area and object without their required attributes, and input type=image without alt, are reported (ported from validator/a11y-alt-text)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute']
});
