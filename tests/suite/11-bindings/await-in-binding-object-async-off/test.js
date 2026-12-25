import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await', 'bind.early.expression'],
	description: 'A member expression on an await expression is not a valid binding target: it is rejected with bind_invalid_expression, not experimental_async (experimental.async not set)',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
