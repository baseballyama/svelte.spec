import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.unresolved'],
	description: 'A component name that is not declared in any scope is evaluated as a reference to a global variable',
	kind: 'runtime',
	html: '<p>a</p>'
});
