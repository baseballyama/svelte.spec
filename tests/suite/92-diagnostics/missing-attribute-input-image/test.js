import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.input-image'],
	description: 'input type=image needs alt, aria-label or aria-labelledby',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
