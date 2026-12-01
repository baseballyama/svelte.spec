import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.nullish', 'each.collection.other', 'each.fallback'],
	description: 'null and undefined are treated as empty lists, as are values that are neither array-like nor iterable (Array.from yields an empty array); the else clause is rendered for each',
	kind: 'runtime',
	html: '<p>empty</p><p>empty</p><p>empty</p><p>empty</p><p>empty</p><p>empty</p><p>empty</p><p>empty</p><p>empty</p>'
});
