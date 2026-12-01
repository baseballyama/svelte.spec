import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.referenced-locally"],
	description: "Reading a derived at the same function depth as its declaration warns state_referenced_locally",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
