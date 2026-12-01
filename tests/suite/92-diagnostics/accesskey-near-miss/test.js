import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.accesskey'],
	description: 'Other attribute names are not',
	kind: 'compile',
	warnings: []
});
