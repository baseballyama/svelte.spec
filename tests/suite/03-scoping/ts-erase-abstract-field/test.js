import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.declarations'],
	description: 'An abstract property declaration is removed: it does not define a field that would shadow the getter of a subclass',
	kind: 'runtime',
	html: '<p>1 0</p>'
});
