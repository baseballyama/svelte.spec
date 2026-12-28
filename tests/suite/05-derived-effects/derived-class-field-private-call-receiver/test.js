import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field'],
	description:
		'A call or tagged template whose callee is a private derived field passes the object as this',
	kind: 'runtime',
	html: '<p>5,5,5</p>'
});
