import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.distracting'],
	description: 'Other elements are not distracting',
	kind: 'compile',
	warnings: []
});
