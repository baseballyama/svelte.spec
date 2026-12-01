import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role'],
	description: 'Lists, list items, and a/area without href may repeat their implicit role',
	kind: 'compile',
	warnings: []
});
