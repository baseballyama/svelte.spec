import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.truthiness'],
	description: 'A test is truthy iff ToBoolean of its value is true',
	kind: 'runtime',
	html: '<output>FFFFFFFFTTTTTTTTT</output>'
});
