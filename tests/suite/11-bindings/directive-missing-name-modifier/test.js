import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.missing-name', 'bind.syntax.modifiers'],
	description: 'A bind directive whose directive text starts with a modifier separator has an empty binding name and is rejected',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
