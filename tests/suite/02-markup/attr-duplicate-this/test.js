import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "An attribute named this is exempt from the duplicate check",
	kind: 'compile',
	warnings: []
});
