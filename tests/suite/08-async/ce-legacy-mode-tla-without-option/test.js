import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.order'],
	description: 'Without experimental.async, a top-level await in a legacy-mode component is rejected with experimental_async rather than legacy_await_invalid',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
