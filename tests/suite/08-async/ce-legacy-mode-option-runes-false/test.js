import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.runes-only'],
	description: 'A suspending await in a component compiled with runes: false is rejected with legacy_await_invalid when experimental.async is true',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true }, runes: false },
	error: { code: 'legacy_await_invalid' }
});
