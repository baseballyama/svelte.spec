import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await', 'bind.early.expression', 'async.enable.illegal-directive'],
	description: 'A member expression on an await expression is not a valid binding target: it is rejected with bind_invalid_expression, not illegal_await_expression (experimental.async true)',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' },
	compileOptions: { experimental: { async: true } }
});
