import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-template'],
	description: 'Without experimental.async, an await in a use: directive is rejected with experimental_async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
