import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-legacy"],
	description: "Top-level await in a component forced into legacy mode",
	kind: 'compile-error',
	compileOptions: {"experimental":{"async":true}},
	error: { code: "legacy_await_invalid" }
});
