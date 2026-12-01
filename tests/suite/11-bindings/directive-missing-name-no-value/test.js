import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.missing-name'],
	description: 'bind: without a name and without a value is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
