import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.value.empty-unquoted', 'attr.syntax.equals-whitespace'],
	description: 'An `=` followed by white space and the end of the start tag has no value (expected_attribute_value)',
	kind: 'compile-error',
	error: { code: 'expected_attribute_value' }
});
