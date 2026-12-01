import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.assignment-in-nested-function"],
	description: "An assignment in a nested function before the declaration is accepted",
	kind: 'compile',
	warnings: []
});
