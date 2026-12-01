import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.has', 'context.all'],
	description: 'hasContext reports whether a key was set (even to undefined); getAllContexts returns a Map of all entries visible to the component, inherited ones first',
	kind: 'runtime',
	html: '<p>true true false</p><p>true a=1,b=undefined,own=3</p>'
});
