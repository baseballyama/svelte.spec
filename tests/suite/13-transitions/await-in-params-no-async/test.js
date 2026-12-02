import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.await'],
	description: 'Without the experimental.async option, an await expression in the parameters of a transition directive is rejected with experimental_async',
	kind: 'compile-error',
	error: { code: 'experimental_async' }
});
