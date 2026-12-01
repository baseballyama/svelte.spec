import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.array-like', 'each.server'],
	description: 'The length of an array-like collection is converted with ToLength, as Array.from does (reference bug: the server indexes up to the raw length and tests it with !== 0)',
	kind: 'runtime',
	html: '<p>[x][y]</p><p>E</p><p>E</p><p>E</p>'
});
