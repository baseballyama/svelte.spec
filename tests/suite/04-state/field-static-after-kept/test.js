import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.static-same-name'],
	description: 'A static class field that follows an instance state field of the same name exists at run time (expected failure: the reference client removes it from the generated class)',
	kind: 'runtime',
	html: '<p>0 1</p>'
});
