import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'The redundant words must be whole words: image., my-photo, a decoded character reference and Picture! are reported; photos, photo_1 and pictures are not',
	kind: 'compile-warning',
	warnings: ['a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_img_redundant_alt']
});
