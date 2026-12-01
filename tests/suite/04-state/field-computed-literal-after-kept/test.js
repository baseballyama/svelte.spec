import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-assignment-field-after'],
	description: 'A computed class field with a literal key that follows the state field of the same name exists at run time and defines the own property (expected failure: the reference client removes it from the generated class)',
	kind: 'runtime',
	html: '<p>1</p>'
});
