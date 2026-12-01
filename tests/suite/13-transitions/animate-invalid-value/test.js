import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.value.invalid'],
	description: 'An animate directive value with text is directive_invalid_value',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
