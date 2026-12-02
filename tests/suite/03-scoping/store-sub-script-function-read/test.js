import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.script-read'],
	description: 'A store subscription read only inside an exported function reads the current value. Server mode is omitted because the test calls the instance exports, which the server render does not provide',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>x</p>',

	test({ assert, instance, flushSync }) {
		assert.equal(instance.get_count(), 0);
		instance.increment();
		flushSync();
		assert.equal(instance.get_count(), 1);
	}
});
