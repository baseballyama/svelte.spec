import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'An await expression as the whole binding expression is neither an identifier nor a member expression and is rejected with bind_invalid_expression (experimental.async false)',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' },
	compileOptions: { experimental: { async: false } }
});
