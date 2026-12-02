import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.placement.valid', 'state.decl.read', 'state.decl.write'],
	description:
		'Development mode: a $state loop variable declared in a for statement initializer is read and updated as a value',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>01</p>'
});
