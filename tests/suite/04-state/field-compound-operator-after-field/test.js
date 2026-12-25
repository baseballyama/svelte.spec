import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.invalid-operator'],
	description: 'A compound assignment is not a state field declaration, so this.x ||= $state(0) after a class field x = 1 is a misplaced rune, not a duplicate member (expected failure: the reference reports duplicate_class_field)',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
