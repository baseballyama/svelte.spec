import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.value.invalid'],
	description: 'A use: directive whose unquoted value has two expression chunks is directive_invalid_value',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
