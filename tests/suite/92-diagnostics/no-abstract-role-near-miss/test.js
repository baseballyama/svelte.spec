import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.no-abstract-role'],
	description: 'region is a concrete role',
	kind: 'compile',
	warnings: []
});
