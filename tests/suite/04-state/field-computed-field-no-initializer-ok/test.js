import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment-field"],
	description: "Near miss: a computed literal class field without an initializer before the state field of the same name is accepted",
	kind: 'compile',
	warnings: []
});
