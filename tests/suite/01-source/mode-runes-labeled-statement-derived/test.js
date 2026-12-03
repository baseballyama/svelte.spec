import { defineTest } from '#harness';

export default defineTest({
spec: ['mode.runes.other-labels'],
	description: 'A labeled if statement at the top level of a runes mode instance script is an ordinary statement',
	kind: 'runtime',
	html: '<p>correct</p>'
});
