import { defineTest } from '#harness';

export default defineTest({
spec: [
		'source.interface.instance-export-value',
		'source.interface.instance-export-functions',
		'source.interface.instance-export-assign-state',
		'source.interface.instance-export-module-binding',
		'source.script.export-undeclared'
	],
	description: 'mount returns the instance exports; reads return current values and assigning an exported $state updates the instance (server rendering exposes no instance)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0 0</p>',

	test({ instance, target, assert, flushSync }) {
		assert.equal(instance.version, 1);
		assert.equal(instance.name, 'counter');
		assert.equal(instance.shared, 'module');
		assert.equal(typeof instance.Thing, 'function');
		assert.equal(instance.count, 0);

		instance.increment();
		flushSync();
		assert.equal(instance.count, 1);
		assert.equal(instance.doubled, 2);
		assert.htmlEqual(target.innerHTML, '<p>1 2</p>');

		instance.count = 10;
		flushSync();
		assert.equal(instance.doubled, 20);
		assert.htmlEqual(target.innerHTML, '<p>10 20</p>');
	}
});
