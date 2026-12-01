import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.const"],
	description: "Assigning to a derived declared with const is rejected",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
