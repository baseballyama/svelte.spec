import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-allowed", "mode.await-instance"],
	description: "Top-level await is accepted with experimental.async: with no runes option and no rune, the await selects runes mode (in legacy mode it would be legacy_await_invalid)",
	kind: 'compile',
	compileOptions: {"experimental":{"async":true}},
	warnings: []
});
