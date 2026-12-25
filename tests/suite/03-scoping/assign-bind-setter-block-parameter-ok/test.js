import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.allowed'],
	description: 'The same with a function body in braces',
	kind: 'compile',
	warnings: []
});
