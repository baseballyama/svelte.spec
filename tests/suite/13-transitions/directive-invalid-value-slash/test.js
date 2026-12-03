import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.value.invalid'],
	description: 'A transition directive whose value is the unquoted text / (as in in:f=/>) is directive_invalid_value; the tag ends at > and needs an end tag',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
