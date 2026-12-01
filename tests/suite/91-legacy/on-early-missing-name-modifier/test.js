import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.missing-name'],
	description: 'An on: directive whose name is empty before the first modifier is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
