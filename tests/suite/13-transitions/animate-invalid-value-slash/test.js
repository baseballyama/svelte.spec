import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.value.invalid'],
	description: 'An animate directive whose value is the unquoted text / (as in animate:f=/>) is directive_invalid_value; the tag ends at > and needs an end tag',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
