import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.private-receiver'],
	description:
		'A call of a function held by a private state field in the constructor passes the object as this',
	kind: 'runtime',
	html: '<p>5</p>'
});
