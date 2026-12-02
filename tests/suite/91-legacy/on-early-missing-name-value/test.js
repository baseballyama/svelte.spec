import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.missing-name'],
	description: 'An on: directive with a value and an empty event type is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
