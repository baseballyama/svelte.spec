import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.object'],
	description: 'A regular expression literal as class value is converted to a String, while a regular expression from a variable is an object without truthy enumerable keys (no class)',
	kind: 'runtime',
	html: '<p class="/a/"></p><p></p>'
});
