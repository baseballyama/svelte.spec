import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.snippet'],
	description: 'A default value of a snippet parameter does not see the declarations of the body',
	kind: 'runtime',
	html: '<p>outer inner</p>'
});
