import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'Alt text with image, picture or photo is reported (ported from validator/a11y-img-redundant-alt)',
	kind: 'compile-warning',
	warnings: ['a11y_img_redundant_alt', 'a11y_img_redundant_alt', 'a11y_img_redundant_alt']
});
