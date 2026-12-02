import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.runes-only', 'async.enable.option'],
	description: 'A component without a runes option that contains a suspending await is in runes mode (see mode determination), so with experimental.async it is accepted and legacy_await_invalid is not reported',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
