import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.anywhere'],
	description: '$state.eager in a default value of an each context pattern',
	kind: 'runtime',
	html: '<p>1</p>'
});
