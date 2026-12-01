import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'alt text containing image, picture or photo as a word is reported',
	kind: 'compile-warning',
	warnings: ['a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_incorrect_aria_attribute_type_boolean']
});
