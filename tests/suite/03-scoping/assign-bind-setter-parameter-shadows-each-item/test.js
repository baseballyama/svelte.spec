import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.allowed'],
	description: 'The parameter of an arrow function that is the setter of a bind: directive can be assigned, also if it has the name of an each item',
	compileOptions: { runes: true },
	kind: 'compile',
	warnings: []
});
