import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.await-template', 'mode.option-false', 'async.enable.runes-only'],
	description: 'Contrast for mode-await-template-attribute-accepted: with runes: false the same source is in legacy mode and is rejected',
	kind: 'compile-error',
	compileOptions: { runes: false, experimental: { async: true } },
	error: { code: 'legacy_await_invalid' }
});
