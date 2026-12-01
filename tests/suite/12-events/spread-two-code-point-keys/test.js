import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.other-case'],
	description: 'Spread keys On and oN (two code points) are ordinary attributes; longer keys starting with another case of on are neither handlers nor attributes',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div id="a" on="x"></div><div id="b" on="y"></div><div id="c"></div>'
});
