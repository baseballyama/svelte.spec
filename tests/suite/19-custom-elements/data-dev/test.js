import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.defined-no-setter', 'ce.data.undefined-object', 'ce.data.undefined-primitive', 'ce.data.update'],
	description: 'In development mode, attributes of custom elements are applied the same way: setters of defined elements, String attributes without setter, properties for objects on undefined elements, and again on update (client and hydrate)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ assert, target, flushSync }) {
		const defined = target.querySelector('ce-t-data-dev');
		const undef = target.querySelector('ce-t-data-dev-undefined');
		assert.deepEqual(defined.calls, [{ n: 0 }]);
		assert.equal(defined.getAttribute('bar'), '[object Object]');
		assert.deepEqual(undef.obj, { n: 0 });
		assert.equal(undef.getAttribute('str'), 's');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(defined.calls, [{ n: 0 }, { n: 1 }]);
		assert.deepEqual(undef.obj, { n: 1 });
	}
});
