import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.global'],
	description: 'Reading an unresolved reference that is not a property of the global object throws a ReferenceError',
	kind: 'runtime',
	html: '<p>ReferenceError</p>'
});
