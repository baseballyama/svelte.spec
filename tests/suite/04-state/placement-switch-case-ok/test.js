import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.placement.valid', 'state.decl.read', 'state.decl.write'],
	description:
		'A state variable declared directly in a case of a switch statement is read and written as a state variable',
	kind: 'runtime',
	html: '<p>1</p>'
});
