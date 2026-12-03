import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.bind.export'],
	description: 'A binding whose name is an export of the child, not a prop, is not an error; it does not read the export (production mode)',
	kind: 'runtime',
	compileOptions: { dev: false },
	html: '<p>child</p><span>parent</span>'
});
