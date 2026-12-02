import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-class-component'],
	description: 'createClassComponent with hydrate: true hydrates (or, if the markup does not match, mounts into) the target synchronously and returns a working instance (hydrate mode only: the markup is copied from a server-rendered nested instance)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [[1, '0']]);
		const button = target.querySelectorAll('button')[1];
		button.click();
		flushSync();
		assert.equal(button.textContent, '1');
	}
});
