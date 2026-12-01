import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.missing-name'],
	description: 'A bind directive with an empty name is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
