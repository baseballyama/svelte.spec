import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-role'],
	description: 'Known roles, dynamic roles and roles without value are not reported',
	kind: 'compile',
	warnings: []
});
