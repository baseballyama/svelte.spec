import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.invalid-handler"],
	description: "An attribute named exactly on, or with another case of the prefix, may have a text value",
	kind: 'compile',
	warnings: []
});
