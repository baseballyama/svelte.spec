import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.value'],
	description: 'An on: directive whose value contains text is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
