import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-experimental"],
	description: "Top-level await in the instance script requires experimental.async",
	kind: 'compile-error',
	error: { code: "experimental_async" }
});
