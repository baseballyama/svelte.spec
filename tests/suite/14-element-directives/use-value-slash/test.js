import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.value.invalid'],
	description: 'A use: directive whose value is the unquoted value / is directive_invalid_value; the / is the value, so the tag ends at > and needs an end tag',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
