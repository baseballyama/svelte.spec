import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.uncloneable', 'state.snapshot.tojson'],
	description: 'A function with a toJSON property is returned as is, without a call of toJSON, while an instance of a class with a toJSON method is replaced',
	kind: 'runtime',
	html: '<p>true {"a":1}</p>'
});
