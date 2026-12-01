import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment-field-after"],
	description: "Near miss: a computed literal class field that follows the state field of the same name is accepted",
	kind: 'compile',
	warnings: []
});
