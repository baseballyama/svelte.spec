import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.assign-pattern'],
	description: 'A shorthand property whose name is a store subscription reads the property of that name ($b) and sets the store',
	kind: 'runtime',
	html: '<p>A|B|undefined</p>'
});
