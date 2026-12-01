import { defineTest } from '#harness';

export default defineTest({
spec: ['source.script.end-tag'],
	description: 'The script end tag may contain white space before >',
	kind: 'runtime',
	html: '<p>x</p>'
});
