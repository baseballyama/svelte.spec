import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.value.invalid'],
	description: 'An empty quoted transition directive value is directive_invalid_value',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
