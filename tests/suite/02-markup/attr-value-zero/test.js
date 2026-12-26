import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-progress'],
	description: 'A value of 0 of an li or meter element gives the content attribute value="0" (expected failure in client mode: the reference skips the assignment, because the property is already 0)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<ol><li value="0">a</li></ol><meter value="0"></meter>'
});
