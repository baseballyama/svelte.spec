import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.constructor-invalid', 'lib.reactivity.map.constructor-unvalidated'],
	description: 'in production mode, new SvelteMap destructures each entry: a string entry is accepted and a non-iterable entry throws a TypeError; the server variant is the native Map',
	kind: 'runtime',

	test({ module: m, assert, mode }) {
		assert.throws(() => new m.SvelteMap(5), TypeError);
		assert.throws(() => new m.SvelteMap([1]), TypeError);
		if (mode === 'server') {
			assert.throws(() => new m.SvelteMap(['ab']), TypeError);
			assert.deepEqual([...new m.SvelteMap([{ 0: 'a', 1: 'b' }])], [['a', 'b']]);
		} else {
			assert.deepEqual([...new m.SvelteMap(['ab'])], [['a', 'b']]);
			assert.throws(() => new m.SvelteMap([{ 0: 'a', 1: 'b' }]), TypeError);
		}
	}
});
