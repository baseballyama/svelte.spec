import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.plain-objects'],
	description: 'An own enumerable property whose key is __proto__ is copied as an own property: the prototype of the copy stays Object.prototype',
	kind: 'runtime',
	html: '<p>__proto__,ordinary true false 42</p><p>__proto__,ordinary true false 42</p>'
});
