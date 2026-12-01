import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.early.value'],
	description: 'A let: directive value must be an expression',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
