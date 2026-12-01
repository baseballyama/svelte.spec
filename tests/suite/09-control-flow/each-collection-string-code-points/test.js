import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.iterable', 'each.server'],
	description: 'A string is iterated by code points, as Array.from does (reference bug: the server indexes strings by UTF-16 code units, splitting the surrogate pair)',
	kind: 'runtime',
	html: '<p><i>a</i><i>\u{1F600}</i><i>b</i></p>'
});
