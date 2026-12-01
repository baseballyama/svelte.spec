import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.value.invalid'],
	description: 'A transition directive value mixing text and an expression is directive_invalid_value',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
