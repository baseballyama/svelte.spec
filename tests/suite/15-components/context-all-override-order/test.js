import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.all', 'context.get.nearest', 'context.set.own-component'],
	description: 'getAllContexts lists inherited keys in the order in which they were first set, with the value of the nearest setter (also when the instance itself overrides a key), followed by the keys first set by the instance',
	kind: 'runtime',
	html: '<p>a=child,z=root,b=middle,own=c child</p>'
});
