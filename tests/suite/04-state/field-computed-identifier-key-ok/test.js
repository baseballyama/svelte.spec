import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment-field-identifier-key"],
	description: "A computed class field whose key is an identifier expression ([x], naming a variable) is not a field named x, so it does not conflict with the state field x",
	kind: 'compile',
	warnings: []
});
