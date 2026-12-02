import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.bind-rest'],
	description: 'A binding to a member of an identifier that is not declared by a rest element of an enclosing each block emits no warning, even if a rest element elsewhere has the same name',
	kind: 'compile',
	warnings: []
});
