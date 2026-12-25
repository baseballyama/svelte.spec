import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.await'],
	description: 'A default value of a then pattern does not see the declarations of the branch',
	kind: 'runtime',
	html: '<p>outer inner</p>'
});
