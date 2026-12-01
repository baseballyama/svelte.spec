import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment"],
	description: "Reading a state field before its declaration, and assigning it after, is accepted",
	kind: 'compile',
	warnings: []
});
