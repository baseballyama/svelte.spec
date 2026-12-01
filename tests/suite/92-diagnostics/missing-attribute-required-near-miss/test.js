import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'Any one of the required attributes, with any value, or a spread suffices',
	kind: 'compile',
	warnings: []
});
