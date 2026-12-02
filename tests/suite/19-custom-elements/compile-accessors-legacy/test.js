import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessors', 'ce.compile.accessor-sync', 'ce.compile.accessor-legacy-undefined'],
	description: 'In legacy mode, a custom element component mounted as an ordinary component has enumerable accessors for its export let props; setting one flushes synchronously, and undefined is stored as is',
	kind: 'runtime',
	compileOptions: { customElement: true, runes: false },
	html: '<p>1 b</p>',

	test({ assert, target, instance, logs }) {
		for (const key of ['a', 'b']) {
			const descriptor = Object.getOwnPropertyDescriptor(instance, key);
			assert.equal(typeof descriptor.get, 'function');
			assert.equal(descriptor.enumerable, true);
		}
		assert.equal(instance.fn(), 'fn');
		assert.deepEqual(logs, ['a 1']);
		instance.a = 5;
		assert.htmlEqual(target.innerHTML, '<p>5 b</p>');
		assert.deepEqual(logs, ['a 1', 'a 5']);
		instance.a = undefined;
		assert.htmlEqual(target.innerHTML, '<p> b</p>');
		assert.equal(instance.a, undefined);
	}
});
