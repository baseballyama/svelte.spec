import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.runes-only'],
	description: 'A suspending await in a legacy-mode component is rejected even with experimental.async',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true }, runes: false },
	error: { code: 'legacy_await_invalid' }
});
