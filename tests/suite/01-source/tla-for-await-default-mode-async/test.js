import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.for-await', 'source.tla.for-await', 'source.tla.instance-legacy'],
	description: 'for await does not select runes mode: with experimental.async and no runes option or rune, the component is in legacy mode and is rejected',
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'legacy_await_invalid' }
});
