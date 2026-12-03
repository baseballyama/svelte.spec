import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.hygiene-globals'],
	description: 'With the component name option set to Set, the global reference Set in the instance script and the template still denotes the global constructor (ported from runtime-legacy/deconflict-component-name-with-global)',
	kind: 'runtime',
	compileOptions: { name: 'Set' },
	html: '<p>true function</p>'
});
