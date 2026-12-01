import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.early.missing-name'],
	description: 'A let: directive with an empty name is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
