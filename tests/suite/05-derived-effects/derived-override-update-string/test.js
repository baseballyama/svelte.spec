import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.update'],
	description: 'An update expression on a derived whose value is a string converts it to a number (expected failure on the server: the reference concatenates)',
	kind: 'runtime',
	html: '<p>number 7 number 8</p><p>number 6 number 6</p>'
});
