import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.runes-only'],
	description: 'In a component in legacy mode, an await directly in the body of an async arrow-function getter of a function binding is rejected with legacy_await_invalid',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'legacy_await_invalid' }
});
