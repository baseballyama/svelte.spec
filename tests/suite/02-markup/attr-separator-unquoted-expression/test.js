import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.syntax.separator', 'attr.value.unquoted'],
	description:
		'The } of an expression tag in an unquoted value does not end the attribute, so an attribute cannot follow it without white space',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
