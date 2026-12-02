import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await'],
	description: 'With experimental.async, an await directly in the body of an async arrow getter of a function binding counts as not inside a function and is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'illegal_await_expression' }
});
