import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.iterable', 'each.server'],
	description: 'A collection that has both a length property and an iterator is iterated (reference bug: the server indexes it by length)',
	kind: 'runtime',
	html: '<p><i>iter</i><i>iter2</i></p>'
});
