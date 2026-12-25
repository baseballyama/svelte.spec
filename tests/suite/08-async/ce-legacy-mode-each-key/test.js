import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.runes-only'],
	description: 'await in the key expression of an each block in legacy mode is rejected, also with experimental.async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true }, runes: false },
	error: { code: 'legacy_await_invalid' }
});
