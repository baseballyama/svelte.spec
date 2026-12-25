import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.class-expression'],
	description: 'The name of a class expression is visible in its heritage, where it is not yet initialized',
	kind: 'runtime',
	html: '<p>outer ReferenceError</p>'
});
