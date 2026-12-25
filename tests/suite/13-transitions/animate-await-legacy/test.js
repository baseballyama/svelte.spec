import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.await', 'async.enable.runes-only'],
	description: 'An await expression in the parameters of an animate directive in legacy mode with experimental.async is reported as legacy_await_invalid',
	kind: 'compile-error',
	compileOptions: { runes: false, experimental: { async: true } },
	error: { code: 'legacy_await_invalid' }
});
