import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessors', 'ce.compile.accessor-sync', 'ce.compile.accessor-fallback'],
	description: 'A custom element component mounted as an ordinary component has accessors for its declared props; setting one flushes synchronously and undefined selects the fallback',
	kind: 'runtime',
	compileOptions: { customElement: true },
	html: '<p>1 b</p>',

	test({ assert, target, instance, logs }) {
		for (const key of ['a', 'b']) {
			const descriptor = Object.getOwnPropertyDescriptor(instance, key);
			assert.equal(typeof descriptor.get, 'function');
			assert.equal(descriptor.enumerable, true);
		}
		assert.equal(instance.a, 1);
		assert.deepEqual(logs, ['effect 1']);

		instance.a = 5;
		// no flushSync: the setter flushes
		assert.htmlEqual(target.innerHTML, '<p>5 b</p>');
		assert.deepEqual(logs, ['effect 1', 'effect 5']);
		assert.equal(instance.a, 5);

		instance.a = undefined;
		assert.htmlEqual(target.innerHTML, '<p>1 b</p>');
		assert.equal(instance.a, 1);
	}
});
