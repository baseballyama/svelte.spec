import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.instance-scope', 'scope.global'],
	description: 'A var declared inside a reactive statement is not visible outside the statement',
	kind: 'runtime',
	html: '<p>1 undefined</p>'
});
