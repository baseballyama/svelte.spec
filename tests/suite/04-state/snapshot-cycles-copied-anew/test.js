import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.cycles'],
	description: 'In one snapshot, an array, a plain object and an object with toJSON that are reached twice yield one copy; a Map, a Set, a Date and a structured-cloned object are copied each time',
	kind: 'runtime',
	html: '<p>true true true false false false false</p>'
});
