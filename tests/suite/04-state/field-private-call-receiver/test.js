import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.private-receiver'],
	description:
		'A call or tagged template whose callee is a private state field passes the object as this',
	kind: 'runtime',
	html: '<p>5,5,5,5</p>'
});
