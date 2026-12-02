import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.mount'],
	description: '$set of the object returned by mount assigns the enumerable keys (own or inherited) that are properties of the object, through the accessors, and ignores the others',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { compatibility: { componentApi: 4 } },
	html: '<p>1 2</p>',
	test({ assert, instance, target }) {
		const next = Object.create({ b: 20 });
		next.a = 10;
		next.unknown = 'x';
		instance.$set(next);
		assert.htmlEqual(target.innerHTML, '<p>10 20</p>');
		assert.equal('unknown' in instance, false);
	}
});
