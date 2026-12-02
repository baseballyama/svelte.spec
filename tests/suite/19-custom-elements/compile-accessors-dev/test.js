import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessors', 'ce.compile.accessor-sync', 'ce.compile.accessor-fallback'],
	description: 'In development mode a custom element component mounted as an ordinary component has the same prop accessors: setting one flushes synchronously and undefined selects the fallback',
	kind: 'runtime',
	compileOptions: { customElement: true, dev: true },
	html: '<p>1</p>',

	test({ assert, target, instance, logs }) {
		const descriptor = Object.getOwnPropertyDescriptor(instance, 'a');
		assert.equal(typeof descriptor.get, 'function');
		assert.equal(descriptor.enumerable, true);
		instance.a = 2;
		assert.htmlEqual(target.innerHTML, '<p>2</p>');
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
		instance.a = undefined;
		assert.htmlEqual(target.innerHTML, '<p>1</p>');
	}
});
