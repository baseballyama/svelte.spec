import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-experimental", "source.tla.instance-legacy"],
	description: "experimental_async is checked before legacy_await_invalid",
	kind: 'compile-error',
	error: { code: "experimental_async" }
});
