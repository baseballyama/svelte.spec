import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.await-template'],
	description: 'await in the expression of a block selects runes mode: with experimental.async, no runes option and no rune, the component compiles (in legacy mode it would be legacy_await_invalid)',
	kind: 'compile',
	compileOptions: { experimental: { async: true } }
});
