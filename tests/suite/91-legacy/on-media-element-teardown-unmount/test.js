import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.teardown-media'],
	description: 'The listener of an on: directive on a media element is removed when the component that contains the element is unmounted (client and hydrate only: events, mount and unmount do not exist in server rendering)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('.mount').click();
		flushSync();
		target.querySelector('.play').click();
		assert.deepEqual(logs, ['play']);
		target.querySelector('.unmount').click();
		flushSync();
		target.querySelector('.play').click();
		assert.deepEqual(logs, ['play']);
	}
});
