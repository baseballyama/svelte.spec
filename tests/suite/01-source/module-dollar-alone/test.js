import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.dollar-dollar"],
	description: "A free reference to $",
	kind: 'compile-error',
	error: { code: "global_reference_invalid" }
});
