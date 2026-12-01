import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.profile.experimental-async.gated"],
	description: "Without experimental.async, await in a template expression is rejected",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "experimental_async" }
});
