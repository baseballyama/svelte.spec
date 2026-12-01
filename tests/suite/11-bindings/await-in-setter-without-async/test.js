import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await'],
	description: 'Without experimental.async, an await in the body of an arrow-function setter is rejected with experimental_async',
	kind: 'compile-error',
	error: { code: 'experimental_async' }
});
