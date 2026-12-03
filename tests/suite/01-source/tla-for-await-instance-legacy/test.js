import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.tla.for-await","source.tla.instance-legacy"],
	description: "A for await statement at the top level of the instance script of a legacy component with experimental.async is legacy_await_invalid",
	kind: 'compile-error',
	compileOptions: { runes: false, experimental: { async: true } },
	error: { code: "legacy_await_invalid" }
});
