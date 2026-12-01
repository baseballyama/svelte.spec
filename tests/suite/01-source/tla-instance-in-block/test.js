import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-experimental"],
	description: "An await inside a block statement at the top level of the instance script is top-level await",
	kind: 'compile-error',
	error: { code: "experimental_async" }
});
