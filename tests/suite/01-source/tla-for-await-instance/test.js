import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.for-await"],
	description: "for await at the top level of the instance script requires experimental.async",
	kind: 'compile-error',
	error: { code: "experimental_async" }
});
