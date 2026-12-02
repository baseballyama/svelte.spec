import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.placement.valid', 'state.decl.read', 'state.decl.write'],
	description:
		'A $state call as the initializer of a for statement declaration is accepted, and reads and updates of the loop variable see the value, not a signal',
	kind: 'runtime',
	html: '<p>01</p>'
});
