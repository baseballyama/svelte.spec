import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-role'],
	description: 'Known roles (also as a list of fallback roles), a dynamic role and a role attribute without value are not reported',
	kind: 'compile',
	warnings: []
});
