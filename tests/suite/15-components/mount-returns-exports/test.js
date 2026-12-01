import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.returns'],
	description: 'mount and hydrate return the instance exports object of the root component',
	kind: 'runtime',
	html: '<p>0</p>',

	test({ target, assert, flushSync, instance }) {
		assert.equal(typeof instance.increment, 'function');
		instance.increment();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p>');
	}
});
