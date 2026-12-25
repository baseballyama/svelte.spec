import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped', 'scope.resolution'],
	description:
		'A store subscription in the discriminant of a switch statement is outside the scope of the cases (expected failure: the reference resolves it in that scope)',
	kind: 'runtime',
	html: '<p>one</p>'
});
