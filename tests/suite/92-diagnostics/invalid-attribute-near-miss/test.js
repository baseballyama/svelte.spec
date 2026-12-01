import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.invalid-attribute'],
	description: 'Other and dynamic href values are fine',
	kind: 'compile',
	warnings: []
});
