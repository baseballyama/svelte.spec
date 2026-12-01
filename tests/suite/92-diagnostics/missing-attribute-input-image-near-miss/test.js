import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.input-image'],
	description: 'A label attribute, a spread or a dynamic type suppress the warning',
	kind: 'compile',
	warnings: []
});
