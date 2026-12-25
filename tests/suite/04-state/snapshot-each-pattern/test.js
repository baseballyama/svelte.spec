import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.anywhere'],
	description: '$state.snapshot in a default value of an each context pattern',
	kind: 'runtime',
	html: '<p>1</p>'
});
