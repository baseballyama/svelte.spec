import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.resolution'],
	description: 'A parameter of a function expression may have the name of the function',
	kind: 'runtime',
	html: '<p>parameter</p>'
});
