import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'aria-hidden="false" does not hide the image, so a redundant alt text is reported',
	kind: 'compile-warning',
	warnings: ['a11y_img_redundant_alt']
});
