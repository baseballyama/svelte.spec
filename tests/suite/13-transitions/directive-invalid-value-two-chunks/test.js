import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.value.invalid'],
	description: 'A transition directive value with two expression chunks is directive_invalid_value',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
