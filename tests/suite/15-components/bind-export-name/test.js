import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.bind.export'],
	description: 'A binding whose name is an export of the child, not a prop, is not an error; it does not read the export',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>child</p><span>parent</span>'
});
